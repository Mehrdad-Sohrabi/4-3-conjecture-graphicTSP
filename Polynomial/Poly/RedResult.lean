import Poly.PrismLift
import Poly.CutResult

/-! # Two rings, with a strict price in each branch and no optimality test -/
namespace Poly.Red
open Gap Gap.Adaptive Gap.Source Gap.Source.Chains Gap.Slots Gap.Terminal
open Poly.PrismCost
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {p a : V} {C : Finset V}

theorem Easy.strict (h : TwoRings G p a C F) (he : Easy G F p a) :
    Strict G p a := by
  obtain ⟨x,y,H,_,_,t,he⟩ := he
  obtain ⟨E,inst,⟨P⟩⟩ := chains_trim t h.sub h.distinct
  obtain ⟨X,hX⟩ := he E P
  apply t.back
  exact (P.network (start H p a) (stop H p a)).two_terminal_robust
    (valid_trim t h.distinct P) (.inl (P.closing _ _))
    (index_node (start H p a)) (index_node (stop H p a))
    ⟨X,(block_iff_robust _ _).mp hX⟩

/-- A large block certifies a strict credit for the actual distribution
on the closed chain graph, whatever the valid chain labelling. -/
theorem Easy.credit (h : TwoRings G p a C F) (he : Easy G F p a) :
    ∃ (x y : V) (H : SimpleGraph V), F.Adj p x ∧ F.Adj a y ∧ Gap.Adaptive.Trim G H p a x y ∧
      ∀ (E : Type) [Fintype E] (P : Chains H (Core H p a) E),
        let J := P.closed.graph
        2 ≤ Coupling.potential J.card (Coupling.Source.evaluate J) (Coupling.Source.cycles J) := by
  obtain ⟨x,y,H,hx,hy,t,he⟩ := he
  refine ⟨_,_,_,hx,hy,t,?_⟩
  intro E inst P
  obtain ⟨X,hX⟩ := he E P
  exact Cut.strict_credit (kernel_trim t h.distinct P) hX

theorem Shape.physical (tag : V ↪ ℕ) (h : Shape G F p a) :
    ∃ (f : Frame) (m n : V → V → ℕ), Tour G m ∧ OpenTour G p a n ∧
      Gap.length m = ((solve f).1.length : ℝ) ∧ Gap.length n = ((solve f).2.length : ℝ) ∧
      Gap.length m + 2 * Gap.length n ≤ 4 * (Fintype.card V : ℝ) - 7 := by
  obtain ⟨_,_,_,_,P,Q,R,hf,hd,_⟩ := h
  exact ⟨PrismCost.pack tag P Q R,PrismCost.physical tag hf hd⟩

theorem selected (h : TwoRings G p a C F) : Strict G p a := by
  rcases menu h with he|he|hp
  · exact he.strict h
  · exact Marked.switch (he.strict h.rev)
  obtain ⟨m,n,hm,hn,hc⟩ := hp.strict
  exact ⟨m,n,hm,hn,by linarith⟩

end Poly.Red
