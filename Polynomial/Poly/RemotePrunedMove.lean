import Poly.RelayLaw
import Poly.PruneJointSpec

/-! Changing the sample masks while retaining all requests and the
specified zero coordinates. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Weave.Hybrid Poly.Coupling.Stack Poly.Coupling.Stack.Bits

variable {p : Coupling.Law (List Bool)} {f : List Bool → List Bool}
    {h : Recorded d C} {hw : Written d C X w} {ho : Downward X} {hL : Oriented h hw r S L}

theorem pruned_rec_bits {F : C.Piece → Idx p → X.Wire → Bool}
    (hp : ∀ v, P v ⊆ inc X.a X.b v)
    (hF : ∀ k, L k = none → F k = (encoding h hw).row p)
    (hv : (recovered L P v).Nonempty) :
    recovered L P v = req L P v ∧
      ∀ e ∈ recovered L P v, ∀ i, Batch.restore (X:=X) ((encoding h hw).row p) F i e =
        (encoding h hw).row p i e := by
  have hv' : v ∈ fiber (C.owner v) := mem_fiber.mpr rfl
  cases hl : L (C.owner v) with
  | none =>
    rw [rec_same hl hv',same_req hl hv']
    rw [rec_same hl hv'] at hv
    exact ⟨rfl,fun e he => Batch.still_bit L hF hl hv' (hp v he)⟩
  | some l =>
    rw [rec_changed hl hv'] at hv
    have hen : v = X.a l.e := by
      by_contra hn
      simp [hn] at hv
    rw [rec_changed hl hv',changed_req hl hv',Pivot.request,ite_eq_left hen,ite_eq_left hen]
    refine ⟨rfl,?_⟩
    intro e he i
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    have hne : part C.packing (X.a e) ≠ part C.packing (X.b e) :=
      fun h => hb (mem_fiber.mpr (h.symm.trans (mem_fiber.mp ha)))
    rw [Batch.restore,ite_eq_right hne]


variable {D : List ℕ}

theorem move_pruned {B : Idx p → X.Wire → Bool}
    (hv : Coupling.Valid p) (hf : ∀ x, (f x).length = (graph (graphInput G,d) w.1).edges.length)
    (hb : ∀ i, (fun e => (f (state p i)).getD ((encoding h hw).idx e).val false) = B i)
    (hpos : ∀ i, 0 < weight p i) (hu : ∑ i, weight p i = 1)
    (ha : ∀ i v, Even ((inc X.a X.b v).filter fun e => B i e).card)
    (hh : ∀ i v, (P v).card = 2 → ∃ e ∈ P v, B i e = true)
    (he : ∀ v, (P v).Nonempty → (∑ i, if flag (P v) (B i) then weight p i else 0) = 2 / 3)
    (hd : ∀ i e, ((encoding h hw).idx e).val ∈ D → B i e = false)
    (hm : ∀ e, ((encoding h hw).idx e).val ∉ D → (∑ i, if B i e then weight p i else 0) = 2 / 3) :
    Outer.Pruned.Spec (encoding h hw) D P (p.map f) := by
  let j := back p f
  have hr (i : Idx (p.map f)) : (encoding h hw).row (p.map f) i = B (j i) := by
    change (fun e => (state (p.map f) i).getD ((encoding h hw).idx e).val false) = _
    rw [back_state]
    exact hb _
  refine ⟨hv.map f,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact hf _
  · intro i
    rw [back_weight]
    exact hpos _
  · simp only [back_weight]
    exact (j.sum_comp (weight p)).trans hu
  · intro i v
    rw [hr,(order_independent X).at_site]
    exact ha _ _
  · intro i v hv
    rw [hr]
    exact hh _ _ hv
  · intro v hv
    simp only [hr,back_weight]
    exact (j.sum_comp (fun t => if flag (P v) (B t) then weight p t else 0)).trans (he _ hv)
  · intro i e he
    rw [hr]
    exact hd _ _ he
  intro e he
  simp only [hr,back_weight]
  exact (j.sum_comp (fun t => if B t e then weight p t else 0)).trans (hm _ he)

end Poly.Layout.Physical.Remote
