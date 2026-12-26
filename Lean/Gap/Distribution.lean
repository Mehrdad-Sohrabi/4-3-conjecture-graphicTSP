import Gap.Common
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Finite union closedness removes the restriction to rational prices.
Strict separation then gives one distribution for all coordinates. -/
noncomputable section
open Finset
namespace Gap

theorem joint_marginals {E : Type} [Fintype E] (P : (E → Bool) → Prop)
    (h : ∀ w : E → ℚ, ∃ C, P C ∧
        3 * (∑ e, if C e then w e else 0) ≤ 2 * ∑ e, w e) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → E → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, P (B i)) ∧
        ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3 := by
  classical
  let A := {C : E → Bool // P C}
  let v : A → E → ℝ := fun C e => if C.val e then 1 else 0
  let x : E → ℝ := fun _ => 2 / 3
  have hd : DenseRange (fun w : E → ℚ => fun e => (w e : ℝ)) :=
    DenseRange.piMap (f := fun _ : E => fun q : ℚ => (q : ℝ)) fun _ => Rat.denseRange_cast
  have minprice (w : E → ℝ) : ∃ C : A, (∑ e, v C e * w e) ≤ ∑ e, x e * w e := by
    refine hd.induction_on (p := fun w => ∃ C : A,
      (∑ e, v C e * w e) ≤ ∑ e, x e * w e) w ?_ ?_
    · rw [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun C =>
        isClosed_le (by fun_prop) (by fun_prop)
    · intro q
      obtain ⟨C, hC, hq⟩ := h q
      refine ⟨⟨C,hC⟩, ?_⟩
      have hi : 3 * (∑ e, if C e then (q e : ℝ) else 0) ≤ 2 * ∑ e, (q e : ℝ) := by
        have hq' := Rat.cast_le (K := ℝ) |>.mpr hq
        push_cast at hq'
        simpa only [apply_ite Rat.cast, Rat.cast_zero] using hq'
      simp only [v, x, ite_mul, one_mul, zero_mul, ← mul_sum]
      linarith
  have hmem : x ∈ convexHull ℝ (Set.range v) := by
    by_contra hsep
    obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((Set.finite_range v).isClosed_convexHull ℝ) hsep
    let b := Pi.basisFun ℝ E
    have key (y : E → ℝ) : (∑ e, y e * f (b e)) = f y := by
      have ht := congrArg f (b.sum_repr y)
      simpa only [b, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] using ht
    obtain ⟨C,hC⟩ := minprice (fun e => f (b e))
    rw [key, key] at hC
    exact (not_lt_of_ge hC) (hu.trans (hf _ (subset_convexHull ℝ _ ⟨C,rfl⟩)))
  obtain ⟨I, inst, p, z, hp, hsum, hz, heq⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  choose C hC using hz
  refine ⟨I, inst, p, fun i => (C i).val, hp, hsum, fun i => (C i).property, ?_⟩
  intro e
  have he := congrFun heq e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hC, v, mul_ite, mul_one, mul_zero, x] at he
  exact he

end Gap
