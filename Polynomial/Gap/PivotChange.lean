import Gap.PivotBalance

/-! # Parity change caused by moving a single exit -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

namespace Redirect
variable (h : X.Redirect A)
include h

variable {d : X.Wire} {C : X.Wire → Bool}

lemma still (hv : v ∈ fiber k)
    (hs : ∀ e ∈ X.outs k, A e = X.a e) :
    ∀ e, A e = v ↔ X.a e = v := by
  intro e
  have he : part M (X.a e) = k → A e = X.a e := by
    intro hh
    by_cases hb : X.b e ∈ fiber k
    · exact h.fixed _ (hh.trans (mem_fiber.mp hb).symm)
    exact hs e (mem_filter.mpr ⟨mem_univ _,mem_fiber.mpr hh,hb⟩)
  have he' := h.same e
  have := mem_fiber.mp hv
  grind

omit h in
lemma across_still (hf : ∀ e, A e = v ↔ X.a e = v) (C : X.Wire → Bool) :
    across X A v C = across X X.a v C := by
  simp only [across,hf]

lemma change_tail (hv : v ∈ fiber k) (hd : d ∈ X.outs k) (ha : A d = x)
    (hf : ∀ e ∈ X.outs k, e ≠ d → A e = X.a e) :
    (Even (across X X.a v C) ↔
      (Even (across X A v C) ↔ (C d = false ∨ (v = x ↔ v = X.a d)))) := by
  have h₁ : ∀ e, e ≠ d → (A e = v ↔ X.a e = v) := by
    intro e hn
    have he : part M (X.a e) = k → A e = X.a e := by
      intro hh
      by_cases hb : X.b e ∈ fiber k
      · exact h.fixed _ (hh.trans (mem_fiber.mp hb).symm)
      exact hf e (mem_filter.mpr ⟨mem_univ _,mem_fiber.mpr hh,hb⟩) hn
    have he' := h.same e
    have := mem_fiber.mp hv
    grind
  have h₂ : part M (X.a d) ≠ part M (X.b d) := by
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hd
    rw [mem_fiber] at h₁ h₂
    exact fun h => h₂ (h.symm.trans h₁)
  have h₃ : X.b d ≠ v := fun h => (mem_filter.mp hd).2.2 (h.symm ▸ hv)
  let f (g : X.Wire → V) (e : X.Wire) :=
    if part M (X.a e) ≠ part M (X.b e) ∧ (g e = v ∨ X.b e = v) ∧ C e then 1 else (0:ℕ)
  have hrem : ∑ e ∈ univ.erase d, f X.a e = ∑ e ∈ univ.erase d, f A e := by
    refine sum_congr rfl (fun e he => ?_)
    simp only [f,h₁ e (mem_erase.mp he).1]
  change Even (∑ e, f X.a e) ↔ (Even (∑ e, f A e) ↔ _)
  rw [← add_sum_erase _ _ (mem_univ d),← add_sum_erase univ (f A) (mem_univ d),hrem,
    Nat.even_add,Nat.even_add]
  generalize Even (∑ e ∈ univ.erase d, f A e) = p
  simp only [f,ha,h₃,or_false]
  cases C d <;> split_ifs <;> simp <;> grind

end Redirect
end Gap.Ear.Wiring
