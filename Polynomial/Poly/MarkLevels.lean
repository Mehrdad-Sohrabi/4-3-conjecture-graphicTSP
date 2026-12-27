import Poly.MarkRep

/-! # Computing levels of a directed acyclic graph from descendant counts

An arc from i to j forces the reachable set at j to be a proper
subset of the reachable set at i. This gives a new order independent
of all of the orders used by the inductive existence arguments.
-/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

variable {W J : Type} [Fintype W] [Fintype J] {P : Dispatch.PlanFor hint d C o r q.1}
  {Y : Ear.Layer.Frame P W J} {e : Edge C.packing G}

open Gap.Ear.Sprout
variable {K D U A : Finset C.Piece} {F B : Finset (Edge C.packing G)}
    {g k : C.Piece → ℕ} {l m : Table} {y : C.Piece}


def directedRows (d : Record) (l : Table) : Rows :=
  (List.range (order d)).map fun i =>
    (l.filter fun z => z.2.1 == i).map fun z => z.2.2

def reachable (d : Record) (l : Table) (i : ℕ) :=
  component (directedRows d l) (pieces d) i

def descendants (d : Record) (l : Table) (i : ℕ) :=
  (pieces d).filter (reachable d l i).contains

def levels (d : Record) (l : Table) :=
  (List.range (order d)).map fun i => (descendants d l i).length

section
variable {α : Type} {E : α ↪ List Bool} {a : α → Record} {i : α → ℕ} {l : α → Table}

@[fun_prop] theorem directedRows_time (hd : ComputableInPolyTime a E ERecord)
    (hl : ComputableInPolyTime l E ET) :
    ComputableInPolyTime (fun t => directedRows (a t) (l t)) E ER := by
  unfold directedRows ER EL
  fun_prop

@[fun_prop] theorem reachable_time (hd : ComputableInPolyTime a E ERecord)
    (hl : ComputableInPolyTime l E ET) (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun t => reachable (a t) (l t) (i t)) E EL := by
  unfold reachable
  fun_prop

@[fun_prop] theorem descendants_time (hd : ComputableInPolyTime a E ERecord)
    (hl : ComputableInPolyTime l E ET) (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun t => descendants (a t) (l t) (i t)) E EL := by
  unfold descendants EL
  fun_prop

@[fun_prop] theorem levels_time (hd : ComputableInPolyTime a E ERecord)
    (hl : ComputableInPolyTime l E ET) :
    ComputableInPolyTime (fun t => levels (a t) (l t)) E EL := by
  unfold levels EL
  fun_prop

end

theorem levels_machine : RunsInPolyTime (encPair ERecord ET) EL
    (fun p : Record × Table => levels p.1 p.2) :=
  runsInPolyTime_of_computableInPolyTime (levels_time (fst _ _) (snd _ _))

noncomputable section

def earLevel (d : Record) (C : Cover G) (l : Table) (v : C.Piece) :=
  (levels d l).getD (name d C v) 0

theorem level_eq (h : Recorded d C) (l : Table) (i : C.Piece) :
    earLevel d C l i = (descendants d l (name d C i)).toFinset.card := by
  have hn : (descendants d l (name d C i)).Nodup :=
    (List.nodup_range.filter _).filter _
  rw [List.toFinset_card_of_nodup hn]
  simp [earLevel,levels,List.getD_eq_getElem?_getD,name_bound h i]

theorem in_descendants {i j : ℕ} :
    j ∈ (descendants d l i).toFinset ↔ j ∈ reachable d l i := by
  rw [List.mem_toFinset,descendants,List.mem_filter,List.contains_iff_mem]
  exact and_iff_right_of_imp (fun h => component_sub h)

theorem directed_step (h : Recorded d C) (R : Represents d C F g l) :
    name d C j ∈ row (directedRows d l) (name d C i) ↔
      ∃ u ∈ F, C.exterior.joins u i j ∧ g j < g i := by
  rw [directedRows,row_range _ (⟨_,name_bound h i⟩ : Fin (order d)),List.mem_map]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨hz,hz'⟩ := List.mem_filter.mp hz
    obtain ⟨u,hu,a,b,hj,hl,rfl⟩ := (R _).mp hz
    obtain rfl : a = i := name_inj h (beq_iff_eq.mp hz')
    obtain rfl : b = j := name_inj h he
    exact ⟨u,hu,hj,hl⟩
  rintro ⟨u,hu,hj,hl⟩
  exact ⟨_,List.mem_filter.mpr ⟨(R.leads h).mpr ⟨hu,hj,hl⟩,beq_iff_eq.mpr rfl⟩,rfl⟩

theorem lower_only (h : Recorded d C) (R : Represents d C F g l)
    (hr : name d C j ∈ reachable d l (name d C i)) : g j ≤ g i := by
  have hh := Layout.sound (p:=((directedRows d l,name d C i),pieces d))
    (fun z => ∃ a, name d C a = z ∧ g a ≤ g i) (fun _ _ he => ⟨i,he.symm,le_rfl⟩)
    (by
      rintro z hz _ ⟨a,rfl,ha⟩ he
      obtain ⟨b,rfl⟩ := (mem_pieces h).mp hz
      obtain ⟨_,_,_,hl⟩ := (directed_step h R (i:=a) (j:=b)).mp he
      exact ⟨b,rfl,hl.le.trans ha⟩) _ hr
  obtain ⟨v,he,hl⟩ := hh
  exact (name_inj h he) ▸ hl

theorem component_tail {A : Rows} {s : List ℕ} {x y : ℕ} (hx : x ∈ s)
    (hy : y ∈ row A x) : component A s y ⊆ component A s x := by
  exact fun _ hz => Layout.sound (p:=((A,y),s)) (fun i => i ∈ component A s x)
    (fun _ hi he => closed hi (.inr ⟨_,comp_self hx,by simpa only [he] using hy⟩))
    (fun _ hi _ hj he => closed hi (.inr ⟨_,hj,he⟩)) _ hz

theorem level_lt (h : Recorded d C) (R : Represents d C F g l)
    (he : e ∈ F) (hj : C.exterior.joins e i j) (hl : g j < g i) :
    earLevel d C l j < earLevel d C l i := by
  rw [level_eq h,level_eq h]
  apply card_lt_card
  constructor
  · intro z hz
    have ht := (directed_step h R).mpr ⟨e,he,hj,hl⟩
    exact in_descendants.mpr (component_tail (name_mem h i) ht (in_descendants.mp hz))
  intro hsub
  have hi : name d C i ∈ reachable d l (name d C i) := comp_self (name_mem h i)
  exact hl.not_ge (lower_only h R (in_descendants.mp (hsub (in_descendants.mpr hi))))

end
end Poly.Layout.Mark
