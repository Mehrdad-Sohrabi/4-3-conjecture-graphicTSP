import Poly.InsideBlocker

/-! # A three-edge cut certifies that two exits are never both absent

This certificate uses the actual law, including its positive row masses.
The shore is only used in the analysis. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Gap.Labelled Gap.Source.Patch Gap.Accounts
open scoped Classical

section
variable {V E I : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {a b : E → V} {B : I → E → Bool} {p : I → ℝ}

theorem crossing_even (hl : ∀ e, a e ≠ b e) (A : E → Bool) (Z : Finset V)
    (he : ∀ v, Even ((inc a b v).filter fun e => A e).card) :
    Even (((crossing a b Z).filter fun e => A e).card) := by
  have hs : Even (∑ v ∈ Z, ((inc a b v).filter fun e => A e).card) :=
    even_sum _ fun v _ => he v
  apply (Nat.even_add.mp (show Even ((∑ v ∈ Z, ((inc a b v).filter fun e => A e).card) +
      ((crossing a b Z).filter fun e => A e).card) from ?_)).mp hs
  simp only [Labelled.inc,crossing,filter_filter,card_filter]
  rw [sum_comm, ← sum_add_distrib]
  apply even_sum
  intro e _
  have hi (v) : (if (a e = v ∨ b e = v) ∧ A e = true then (1:ℕ) else 0) =
      (if a e = v then (A e).toNat else 0) + (if b e = v then (A e).toNat else 0) := by
    have h := hl e
    cases h' : A e <;> simp <;> split_ifs <;> grind
  simp only [hi,sum_add_distrib,sum_ite_eq]
  cases h' : A e <;> by_cases ha : a e ∈ Z <;> by_cases hb : b e ∈ Z <;>
    norm_num [ha,hb]

variable [Fintype I]

theorem crossing_saturated (hl : ∀ e, a e ≠ b e) (hw : Law a b p B)
    (hp : ∀ i, 0 < p i) (Z : Finset V) (hz : (crossing a b Z).card = 3) (i : I) :
    ((crossing a b Z).filter fun e => B i e).card = 2 := by
  let U := crossing a b Z
  let f := fun j => (U.filter fun e => B j e).card
  have hu (j : I) : f j ≤ 2 := by
    have hc : f j ≤ 3 := (card_filter_le _ _).trans hz.le
    have h : Even (f j) := crossing_even hl (B j) Z (hw.even j)
    rw [Nat.even_iff] at h
    omega
  have he : ∑ j, p j * (f j : ℝ) = ∑ j, p j * 2 := by
    simp only [f,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
      mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm,← sum_mul,hw.prob]
    simp only [hw.marginal,sum_const,nsmul_eq_mul,show U.card = 3 from hz]
    norm_num
  have hh := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => mul_le_mul_of_nonneg_left
    (show (f j : ℝ) ≤ 2 by exact_mod_cast hu j) (hp j).le)).mp he i (mem_univ _)
  have h' := mul_left_cancel₀ (hp i).ne' hh
  change f i = 2
  exact_mod_cast h'
end

end Poly.Layout.Physical
