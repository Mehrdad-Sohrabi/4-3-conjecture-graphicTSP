import Gap.Common

/-!
# Degree penalties for capped graphic subtour points

Section 3 of the proposed four-thirds bound. We prove feasibility of the
degree-penalty LP on the original support with cost at most twice the excess
of the subtour point. The triangle estimate uses one common denominator
`D = 2 + ∑ (dᵢ - 2)` on a triple instead of a product.
-/

namespace Gap

open Finset
open scoped Classical
noncomputable section

private def loss (d : ℝ) := (d - 2) / d

private lemma loss_nonneg {d : ℝ} (h : 2 ≤ d) : 0 ≤ loss d :=
  div_nonneg (sub_nonneg.mpr h) (by linarith)

private lemma loss_small {d : ℝ} (h : 2 ≤ d) (h' : d < 3) :
    loss d < 1 / 3 := by
  unfold loss
  apply (div_lt_iff₀ (by linarith : 0 < d)).mpr
  linarith

private lemma loss_mul {d : ℝ} (h : 2 ≤ d) : loss d * d = d - 2 :=
  div_mul_cancel₀ _ (by linarith)

/-- A single vertex contributes enough after multiplying by a common
denominator `D`. Here `u` is the weight on its two incident triangle edges
and `v` is the total weight of the triangle minus one. -/
private lemma loss_contrib {d D u v : ℝ} (h : 2 ≤ d) (hd : d ≤ D)
    (hu : 0 ≤ u) (hv : v ≤ u) : (d - 2) * v ≤ loss d * D * u :=
  calc
    _ ≤ (d - 2) * u := mul_le_mul_of_nonneg_left hv (by linarith)
    _ = loss d * d * u := by rw [loss_mul h]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (loss_nonneg h)) hu

private lemma loss_triangle {a b c x y z : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hX : x ≤ 1) (hY : y ≤ 1) (hZ : z ≤ 1)
    (hcut : 2 ≤ a + b + c - 2 * (x + y + z)) :
    (x - loss a * x - loss b * x) + (y - loss b * y - loss c * y) +
      (z - loss c * z - loss a * z) ≤ 2 := by
  let D := a + b + c - 4
  let v := x + y + z - 1
  have hD : 0 < D := by dsimp [D]; linarith
  have hA := loss_contrib (D := D) (u := x + z) (v := v) ha
    (by dsimp [D]; linarith) (by linarith) (by dsimp [v]; linarith)
  have hB := loss_contrib (D := D) (u := x + y) (v := v) hb
    (by dsimp [D]; linarith) (by linarith) (by dsimp [v]; linarith)
  have hC := loss_contrib (D := D) (u := y + z) (v := v) hc
    (by dsimp [D]; linarith) (by linarith) (by dsimp [v]; linarith)
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = D * (x+y+z) -
          (loss a * D * (x+z) + loss b * D * (x+y) + loss c * D * (y+z)) := by ring
    _ ≤ D * (x+y+z) - ((a-2)*v + (b-2)*v + (c-2)*v) :=
      sub_le_sub_left (add_le_add (add_le_add hA hB) hC) _
    _ = D * 2 + (2 - (a + b + c - 2 * (x + y + z))) := by dsimp [D, v]; ring
    _ ≤ _ := by linarith only [hcut]

variable {V : Type} [Fintype V] {x : V → V → ℝ}

/-- Constraints of (2) restricted to the positive support of `x`.
Including low triples with a missing edge is harmless by the unit bounds. -/
structure PenaltyFeasible (x z : V → V → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ z i j
  symm : ∀ i j, z i j = z j i
  capped : Capped z
  support : ∀ i j, x i j = 0 → z i j = 0
  high : ∀ i, 3 ≤ deg x i → 3 ≤ deg z i
  tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    deg x i < 3 → deg x j < 3 → deg x k < 3 → z i j + z j k + z k i ≤ 2

def penalty (z : V → V → ℝ) : ℝ := ∑ i, |deg z i - 2|

private def charge (x : V → V → ℝ) (i j : V) :=
  if deg x i < 3 ∧ deg x j < 3 then loss (deg x i) * x i j else 0

private def shrink (x : V → V → ℝ) (i j : V) :=
  x i j - charge x i j - charge x j i

private lemma charge_bounds (hd : ∀ i, 2 ≤ deg x i) (hx : ∀ i j, 0 ≤ x i j) (i j : V) :
    0 ≤ charge x i j ∧ charge x i j ≤ loss (deg x i) * x i j := by
  have h := mul_nonneg (loss_nonneg (hd i)) (hx i j)
  unfold charge
  split <;> simp [h]

private lemma shrink_penalty (hd : ∀ i, 2 ≤ deg x i) (hx : ∀ i j, 0 ≤ x i j) :
    penalty (shrink x) ≤ 2 * (cost x - (Fintype.card V : ℝ)) := by
  have hlocal (i : V) :
      |deg (shrink x) i - 2| ≤
        (deg x i - 2 - ∑ j, charge x i j) + ∑ j, charge x j i := by
    have h1 : ∑ j, charge x i j ≤ deg x i - 2 :=
      calc
        _ ≤ ∑ j, loss (deg x i) * x i j :=
          sum_le_sum fun j _ => (charge_bounds hd hx i j).2
        _ = _ := by rw [← Finset.mul_sum]; exact loss_mul (hd i)
    have h2 : 0 ≤ ∑ j, charge x j i :=
      sum_nonneg fun j _ => (charge_bounds hd hx j i).1
    have h3 : deg (shrink x) i = deg x i - (∑ j, charge x i j) - ∑ j, charge x j i := by
      simp only [deg, shrink, sum_sub_distrib]
    rw [h3]
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  unfold penalty
  refine (sum_le_sum fun i _ => hlocal i).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_comm (f := fun i j => charge x j i),
    sub_add_cancel, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  unfold cost
  ring

variable [DecidableEq V] {G : SimpleGraph V}

/-- The subtour cut of a triple written using its internal edges. -/
lemma Feasible.triple (hx : Feasible G x) (hn : 4 ≤ Fintype.card V)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    2 ≤ deg x i + deg x j + deg x k - 2 * (x i j + x j k + x k i) := by
  let S : Finset V := {i, j, k}
  have hs : S ≠ univ := by
    have hc : S.card = 3 := by simp [S, hij, hik, hjk]
    intro he
    rw [he, card_univ] at hc
    omega
  have hor (a : V) : ∑ b ∈ Sᶜ, x a b = deg x a - (x a i + (x a j + x a k)) := by
    unfold deg
    rw [← S.sum_add_sum_compl (x a)]
    simp [S, hij, hik, hjk]
  have ht := hx.cuts S (by simp [S]) hs
  unfold cut at ht
  simp_rw [hor] at ht
  simp [S, hij, hik, hjk] at ht
  have h0 (a : V) : x a a = 0 := hx.supp a a (by simp)
  linarith only [ht, h0 i, h0 j, h0 k, hx.symm i j, hx.symm j k, hx.symm k i]

private lemma shrink_feasible (hn : 4 ≤ Fintype.card V) (hx : Feasible G x)
    (hc : Capped x) : PenaltyFeasible x (shrink x) := by
  have hd := hx.two_le_deg (by omega)
  have slow (i j : V) (hi : deg x i < 3) (hj : deg x j < 3) :
      shrink x i j = x i j - loss (deg x i) * x i j - loss (deg x j) * x i j := by
    simp [shrink, charge, hi, hj, hx.symm j i]
  constructor
  · intro i j
    by_cases h : deg x i < 3 ∧ deg x j < 3
    · rw [slow i j h.1 h.2]
      have hl := loss_small (hd i) h.1
      have hr := loss_small (hd j) h.2
      have hmul := mul_nonneg (by linarith : 0 ≤ 1 - loss (deg x i) - loss (deg x j))
        (hx.nonneg i j)
      linarith only [hmul]
    · have h' : ¬ (deg x j < 3 ∧ deg x i < 3) := fun hh => h hh.symm
      simpa [shrink, charge, h, h'] using hx.nonneg i j
  · intro i j
    unfold shrink
    rw [hx.symm i j]
    ring
  · intro i j
    unfold shrink
    linarith only [hc i j, (charge_bounds hd hx.nonneg i j).1,
      (charge_bounds hd hx.nonneg j i).1]
  · intro i j h
    simp [shrink, charge, hx.symm j i, h]
  · intro i hi
    have h : ∀ j, shrink x i j = x i j := by
      intro j
      simp [shrink, charge, not_lt.mpr hi]
    unfold deg
    simp_rw [h]
    exact hi
  · intro i j k hij hik hjk hi hj hk
    rw [slow i j hi hj, slow j k hj hk, slow k i hk hi]
    exact loss_triangle (hd i) (hd j) (hd k)
      (hx.nonneg i j) (hx.nonneg j k) (hx.nonneg k i)
      (hc i j) (hc j k) (hc k i) (hx.triple hn hij hik hjk)

/-- Continuous construction in Theorem 3.1, before taking an extreme point. -/
theorem exists_penalty (hn : 4 ≤ Fintype.card V) (hx : Feasible G x)
    (hc : Capped x) : ∃ z, PenaltyFeasible x z ∧
      penalty z ≤ 2 * (cost x - (Fintype.card V : ℝ)) :=
  ⟨shrink x, shrink_feasible hn hx hc, shrink_penalty (hx.two_le_deg (by omega)) hx.nonneg⟩


end
end Gap
