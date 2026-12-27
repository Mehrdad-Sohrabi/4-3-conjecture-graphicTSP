import Poly.RedCut
import Poly.RedDecision

/-! # Checking a bounded family of kernel tests suffices for the two rings -/
namespace Poly.Red
open Gap Gap.Adaptive Gap.Source Gap.Slots
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {p a : V} {C : Finset V}

theorem checked (h : TwoRings G p a C F) (hn : ¬ Easy G F p a) :
    TwoRings.Checked G F p a := by
  intro x y H hx hy t
  obtain ⟨E,inst,P,hP⟩ := no_easy hn hx hy t
  exact trim_checked t h.sub h.distinct P hP

theorem menu (h : TwoRings G p a C F) :
    Easy G F p a ∨ Easy G F a p ∨ Shape G F p a := by
  by_cases hp : Easy G F p a
  · exact .inl hp
  by_cases ha : Easy G F a p
  · exact .inr (.inl ha)
  exact .inr (.inr (h.prism_of_tests ⟨checked h hp,checked h.rev ha⟩))

theorem after_rejection (h : TwoRings G p a C F)
    (hp : ¬ Easy G F p a) (ha : ¬ Easy G F a p) :
    ∃ m n, Tour G m ∧ OpenTour G p a n ∧
      Gap.length m + 2 * Gap.length n ≤ 4 * (Fintype.card V : ℝ) - 7 :=
  (((menu h).resolve_left hp).resolve_left ha).strict

end Poly.Red
