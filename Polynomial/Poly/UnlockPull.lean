import Poly.UnlockProject

namespace Poly.Unlock
open Finset Gap Gap.Source Gap.Source.Chains Gap.Adaptive Gap.Shore Gap.Slots Gap.Labelled
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {p q : V}

theorem pull (P : Chains G (Core G p q) E) {X : Finset ℕ}
    (h : Cut.Block P.closed.graph X) :
    ∃ A, 3 ≤ A.card ∧ Gap.Adaptive.Protected G p q A := by
  choose i hi using fun u : ↥X => P.closed.onto u.val (List.mem_toFinset.mp (h.sub u.property))
  let f : ↥X → V := fun u => (i u).val
  have hf : Function.Injective f := by
    intro u v he
    have h₁ : i u = i v := Subtype.ext he
    exact Subtype.ext ((hi u).symm.trans ((congrArg Pack.key h₁).trans (hi v)))
  refine ⟨X.attach.image f,by rw [card_image_of_injective _ hf,card_attach]; exact h.large,?_⟩
  intro S hs a ha b hb ha' hb'
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  refine (h.bound _ u.val u.property v.val v.property ?_ ?_).trans (projected_budget P S hs)
  · rw [← hi,in_projected]; exact ha'
  rw [← hi,in_projected]; exact hb'

end Poly.Unlock
