import Poly.MarkSelected

/-! # Physical port classes

Only equality of port indices at a common parent is needed. A diagonal
pair names the physical vertex there, a nondiagonal pair names a full
label at a singleton, and the zero pair is reserved for the dummy.
The table is computed from the actual preferred labels, so an edge of
the prescribed forest has priority over parallel alternatives. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Gap.Contraction

def stamp (d : Record) (j : ℕ) (z : Pair) : Pair :=
  if z == (0,0) || plain d j then z
  else
    let v := if leader d z.1 == j then z.1 else z.2
    (v+1,v+1)

def tint (d : Record) (l : Table) (r x y : ℕ) :=
  stamp d (low r y) (prefer d l r x y)

def classes (d : Record) (l : Table) (r : ℕ) (w : Wood) : Rows :=
  let f := fun i => tint d l r i (childOf w i)
  (List.range w.2.1.length).map fun i => w.2.2.filter fun j => f j == f i

def other (w : Wood) : ℕ := if w.1 == 0 then 1 else 0

def paint (d : Record) (q : Result) :=
  classes d q.1.2.2.2.2.1 q.2.1 q.2.2.2

def select (p : Record × Result) :=
  let q := p.2
  let w := q.2.2.2
  directed w (paint p.1 q) (other w) (links (frameRows q) (frameNames q) w)

variable {α : Type} {e : α ↪ List Bool} {d : α → Record} {l : α → Table}
  {r x y : α → ℕ} {z : α → Pair} {w : α → Wood} {q : α → Result}

@[fun_prop] theorem stamp_time (hd : ComputableInPolyTime d e ERecord)
    (hy : ComputableInPolyTime y e encUnary) (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun i => stamp (d i) (y i) (z i)) e EP := by
  unfold stamp EP
  dsimp only
  fun_prop

@[fun_prop] theorem tint_time (hd : ComputableInPolyTime d e ERecord)
    (hl : ComputableInPolyTime l e ET) (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun i => tint (d i) (l i) (r i) (x i) (y i)) e EP := by
  unfold tint
  fun_prop

@[fun_prop] theorem classes_time (hd : ComputableInPolyTime d e ERecord)
    (hl : ComputableInPolyTime l e ET) (hr : ComputableInPolyTime r e encUnary)
    (hw : ComputableInPolyTime w e EW) :
    ComputableInPolyTime (fun i => classes (d i) (l i) (r i) (w i)) e ER := by
  unfold classes ER EL
  dsimp only
  fun_prop

@[fun_prop] theorem other_time (hw : ComputableInPolyTime w e EW) :
    ComputableInPolyTime (fun i => other (w i)) e encUnary := by
  unfold other
  fun_prop

@[fun_prop] theorem paint_time (hd : ComputableInPolyTime d e ERecord)
    (hq : ComputableInPolyTime q e EX) :
    ComputableInPolyTime (fun i => paint (d i) (q i)) e ER :=
  classes_time hd hq.fst'.snd'.snd'.snd'.snd'.fst' hq.snd'.fst' hq.snd'.snd'.snd'

theorem select_time : ComputableInPolyTime select (encPair ERecord EX) Ballot.EO := by
  have h := snd ERecord EX
  have hw := h.snd'.snd'.snd'
  exact directed_time hw (paint_time (fst _ _) h) (other_time hw)
    (links_time h.fst'.snd'.snd'.snd'.snd'.snd'.fst' h.fst'.snd'.snd'.snd'.fst' hw)

theorem select_machine : RunsInPolyTime (encPair ERecord EX) Ballot.EO select :=
  runsInPolyTime_of_computableInPolyTime select_time

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {j : C.Piece} {u v : Edge C.packing G}

theorem zero : stamp d (name d C j) (0,0) = (0,0) := by simp [stamp]

theorem stamp_eq (h : Recorded d C) (hu : C.owner (C.contact j u) = j) :
    stamp d (name d C j) (code u) =
      if Contraction.Plain j then code u else ((C.contact j u).val + 1,(C.contact j u).val + 1) := by
  have hn : (code u).1 ≠ (code u).2 := by
    have ht := u.property.1.ne
    unfold code sorted
    split <;> exact fun he => ht (by first | exact Fin.ext he | exact Fin.ext he.symm)
  have hz : code u ≠ (0,0) := fun he => hn (by rw [he])
  have he : (if leader d (code u).1 == name d C j then (code u).1 else (code u).2) =
      (C.contact j u).val := by
    change C.owner (if C.owner u.val.1 = j then u.val.1 else u.val.2) = j at hu
    change _ = (if C.owner u.val.1 = j then u.val.1 else u.val.2).val
    have hne : C.owner u.val.1 ≠ C.owner u.val.2 := u.property.2.1
    unfold code sorted
    split <;> simp only [beq_iff_eq,← name_owner h,(name_inj h).eq_iff] <;>
      split_ifs at * <;> grind
  simp only [beq_iff_eq] at he
  simp only [stamp,he,Bool.or_eq_true,beq_iff_eq,hz,plain_iff h,false_or]

theorem stamps (h : Recorded d C) (hu : C.owner (C.contact j u) = j)
    (hv : C.owner (C.contact j v) = j) :
    stamp d (name d C j) (code u) = stamp d (name d C j) (code v) ↔
      (C.mixed j).port u = (C.mixed j).port v := by
  rw [stamp_eq h hu,stamp_eq h hv]
  by_cases hp : Contraction.Plain j
  · rw [ite_eq_left hp,ite_eq_left hp,C.mixed_plain hp,code_inj.eq_iff,(Ear.free_distinct _ _).eq_iff]
  rw [ite_eq_right hp,ite_eq_right hp,ports_iff hu hv hp]
  simp [Fin.val_inj]

theorem classes_spec {V : Type} {I : V → ℕ} {w : Wood} {B : Links.Tree V}
    (h : TreeRead I w B) (d : Record) (l : Table) (r : ℕ) :
    Siblings I B (fun v => tint d l r (I v) (I (B.parent v))) (classes d l r w) := by
  intro v z _ _ _
  let f := fun i => tint d l r i (childOf w i)
  let g := fun i => w.2.2.filter fun j => f j == f i
  change I z ∈ row ((List.range w.2.1.length).map g) (I v) ↔ _
  rw [row_range g (⟨I v,h.bound v⟩ : Fin w.2.1.length)]
  simp only [g,List.mem_filter,h.named,true_and,beq_iff_eq,f,h.parent]

end Poly.Layout.Mark
