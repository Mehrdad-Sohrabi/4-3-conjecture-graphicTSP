import Poly.MarkCertificate
import Gap.EarSproutControl

/-! # Recovering the physical edges and their orientations from the expanded arcs -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

variable {W J : Type} [Fintype W] [Fintype J] {P : Dispatch.PlanFor hint d C o r q.1}
  {Y : Ear.Layer.Frame P W J} {e : Edge C.packing G}


def endName (d : Record) (i : ℕ) (z : Pair) :=
  if leader d z.1 == i then leader d z.2 else leader d z.1

def arc (d : Record) (q : Result) (p : Pair) : Link :=
  let z := prefer d q.1.2.2.2.2.1 q.2.1 p.1 p.2
  let i := low 0 p.1
  (z,i,endName d i z)

def startTable (d : Record) (q : Result) :=
  ((augment (d,q)).map (arc d q)).filter fun e => e.1 != (0,0)

section
variable {α : Type} {E : α ↪ List Bool} {a : α → Record} {b : α → Result}
    {i : α → ℕ} {z : α → Pair}

@[fun_prop] theorem endName_time (hd : ComputableInPolyTime a E ERecord)
    (hi : ComputableInPolyTime i E encUnary) (hz : ComputableInPolyTime z E EP) :
    ComputableInPolyTime (fun t => endName (a t) (i t) (z t)) E encUnary := by
  unfold endName
  fun_prop

@[fun_prop] theorem arc_time (hd : ComputableInPolyTime a E ERecord)
    (hq : ComputableInPolyTime b E EX) (hz : ComputableInPolyTime z E EP) :
    ComputableInPolyTime (fun t => arc (a t) (b t) (z t)) E (encPair EP EP) := by
  unfold arc EP
  dsimp only
  fun_prop

@[fun_prop] theorem base_time (hd : ComputableInPolyTime a E ERecord)
    (hq : ComputableInPolyTime b E EX) :
    ComputableInPolyTime (fun t => startTable (a t) (b t)) E ET := by
  have hh : ComputableInPolyTime (fun t => augment (a t,b t)) E EE := augment_time.comp (hd.prod hq)
  unfold startTable ET
  fun_prop

end

noncomputable section

def record (d : Record) (C : Cover G) (e : Edge C.packing G) (i j : C.Piece) : Link :=
  (code e,name d C i,name d C j)

theorem record_eq {u : Edge C.packing G} {a b : C.Piece} (h : Recorded d C) :
    record d C e i j = record d C u a b ↔ e = u ∧ i = a ∧ j = b := by
  simp [record,code_inj.eq_iff,(name_inj h).eq_iff]

theorem endName_eq (h : Recorded d C) (hj : C.exterior.joins e i j) :
    endName d (name d C i) (code e) = name d C j := by
  have hn : C.owner e.val.1 ≠ C.owner e.val.2 := e.property.2.1
  change (C.owner e.val.1 = i ∧ C.owner e.val.2 = j) ∨
    (C.owner e.val.1 = j ∧ C.owner e.val.2 = i) at hj
  unfold endName code sorted
  split <;> simp only [←name_owner h,beq_iff_eq,(name_inj h).eq_iff] <;> split <;> grind

theorem code_nonzero (u : Edge C.packing G) : code u ≠ (0,0) := by
  unfold code sorted
  split <;> intro he <;> obtain ⟨he₁,he₂⟩ := Prod.mk.inj he <;>
    exact u.property.1.ne (by apply Fin.ext; dsimp at *;omega)

theorem base_mem (h : Recorded d C) (hc : Encodes d q Y) {z : Link} :
    z ∈ startTable d q ↔ ∃ u : Y.Index, record d C (Y.edge u) (Y.start u) (Y.stop u) = z := by
  let key (u : J) := (point d C q.1.2.1 (Y.tail u),point d C q.1.2.1 (Y.head u))
  have he (u : Y.Index) : arc d q (key u.val) =
      record d C (Y.edge u) (Y.start u) (Y.stop u) := by
    unfold arc key record
    dsimp only
    rw [hc.1, Y.eq_live,Y.start_node]
    change (code (Y.edge u),low 0 (name d C (Y.start u)+2),endName d (low 0 (name d C (Y.start u)+2)) (code (Y.edge u))) = _
    rw [show low 0 (name d C (Y.start u)+2) = name d C (Y.start u) by simp [low]]
    rw [endName_eq h (Y.joins_edge u)]
  simp only [startTable,List.mem_filter,List.mem_map,hc.2,bne_iff_ne]
  constructor
  · rintro ⟨⟨_,⟨u,rfl⟩,rfl⟩,hn⟩
    have hu : Y.label u ≠ none := by
      intro hu
      apply hn
      change prefer _ _ _ _ _ = _
      rw [hc.1,hu]
      rfl
    exact ⟨⟨u,hu⟩,(he _).symm⟩
  rintro ⟨u,rfl⟩
  exact ⟨⟨_,⟨_,rfl⟩,he u⟩,code_nonzero _⟩

end
end Poly.Layout.Mark
