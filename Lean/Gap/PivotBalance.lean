import Gap.PivotPattern

/-! # Decomposing the parity at one original vertex -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

namespace Redirect
variable (h : X.Redirect A)
include h

def across (X : Wiring M G) (A : X.Wire → V) (v : V) (C : X.Wire → Bool) :=
  ∑ e, if part M (X.a e) ≠ part M (X.b e) ∧ (A e = v ∨ X.b e = v) ∧ C e then 1 else (0 : ℕ)

lemma split (hv : v ∈ fiber k) (C : X.Wire → Bool) :
    ((inc A X.b v).filter (fun e => C e)).card =
      marks X.a X.b (fiber k) C v + across X A v C := by
  simp only [marks,Missing.inner,inc,filter_filter,card_filter,across,← sum_add_distrib,mem_fiber]
  apply sum_congr rfl
  intro e _
  have hv' := mem_fiber.mp hv
  have hf := h.fixed e
  have hs := h.same e
  split_ifs <;> grind

lemma balance (hv : v ∈ fiber k) {C : X.Wire → Bool}
    (he : Even ((inc A X.b v).filter (fun e => C e)).card) :
    Even (marks X.a X.b (fiber k) C v) ↔ Even (across X A v C) := by
  rwa [h.split hv,Nat.even_add] at he

end Redirect
end Gap.Ear.Wiring
