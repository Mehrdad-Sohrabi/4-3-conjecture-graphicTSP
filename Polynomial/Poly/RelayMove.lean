import Poly.RelayTarget
import Poly.RemoteRunLaw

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
    {h : Recorded d C} {hw : Written d C X w}

def back (p : Coupling.Law (List Bool)) (f : List Bool → List Bool) :
    Idx (p.map f) ≃ Idx p := finCongr (Coupling.Law.length_map _ _)

theorem back_weight (i : Idx (p.map f)) : weight (p.map f) i = weight p (back p f i) := by
  obtain ⟨i,hi⟩ := i
  simp [weight,Coupling.Law.map,back]
  rfl

theorem back_state (i : Idx (p.map f)) : state (p.map f) i = f (state p (back p f i)) := by
  obtain ⟨i,hi⟩ := i
  simp [Weave.Hybrid.state,Coupling.Law.map,back]
  rfl

theorem move_law {B : Idx p → X.Wire → Bool}
    (hv : Coupling.Valid p) (hf : ∀ x, (f x).length = (graph (graphInput G,d) w.1).edges.length)
    (hb : ∀ i, (fun e => (f (state p i)).getD ((encoding h hw).idx e).val false) = B i)
    (ha : Accounts.Law X.a X.b (weight p) B)
    (hh : ∀ i v, (P v).card = 2 → ∃ e ∈ P v, B i e = true)
    (he : ∀ v, (P v).Nonempty → (∑ i, if flag (P v) (B i) then weight p i else 0) = 2 / 3) :
    Outer.Bundled (encoding h hw) P (p.map f) := by
  let j := back p f
  have hr (i : Idx (p.map f)) : (encoding h hw).row (p.map f) i = B (j i) := by
    change (fun e => (state (p.map f) i).getD ((encoding h hw).idx e).val false) = _
    rw [back_state]
    exact hb _
  have hm (e : X.Wire) :
      (∑ i, if (encoding h hw).row (p.map f) i e then weight (p.map f) i else 0) = 2 / 3 := by
    simp only [hr,back_weight]
    exact (j.sum_comp (fun t => if B t e then weight p t else 0)).trans (ha.marginal e)
  refine ⟨⟨hv.map f,?_,?_⟩,⟨?_,?_,?_,hm⟩,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact hf _
  · intro a ha
    obtain ⟨e,he'⟩ := (encoding h hw).idx.surjective ⟨a,ha⟩
    have he := hm e
    unfold Outer.Encoding.row at he
    rw [he'] at he
    have hh : ((p.map f).prob (bit a) true : ℝ) = 2 / 3 :=
      (Outer.real_event (bit a)).symm.trans he
    apply Rat.cast_injective (α:=ℝ)
    push_cast
    exact hh
  · intro i
    rw [back_weight]
    exact ha.pos _
  · simp only [back_weight]
    exact (j.sum_comp (weight p)).trans ha.prob
  · intro i v
    rw [hr]
    exact ((order_independent X).law ha).even _ _
  · intro i v hv
    rw [hr]
    exact hh _ _ hv
  intro v hv
  simp only [hr,back_weight]
  exact (j.sum_comp (fun t => if flag (P v) (B t) then weight p t else 0)).trans (he _ hv)

end Poly.Layout.Physical.Remote
