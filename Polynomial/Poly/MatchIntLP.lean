import Poly.MatchCutLP
import Poly.LPIndex

/-! # Clearing denominators for the finite rational ellipsoid solver -/
namespace Poly.Matching.Linear
open Poly.Face Finset
variable {I J : Type} [Fintype J] [DecidableEq J] {D : ℕ} {t : ℚ}

def integral (D : ℕ) (t : ℚ) : ℤ := ((D:ℚ)*t).num

theorem integral_eq (h : Grid D t) : (integral D t : ℚ) = D*t := by
  obtain ⟨k,hk⟩ := h
  rw [integral,hk,Rat.num_intCast]

def integerRow (p : Point J) : (J → ℤ) × ℤ :=
  (fun j => integral (denom p) (p.r j),integral (denom p) p.mass)

def integerMatrix (L : LP I J) : MatrixLP (I ⊕ J × Bool) J
  | .inl i => integerRow ⟨L.coeff i,L.rhs i⟩
  | .inr (j,false) => (fun k => if k = j then -1 else 0,0)
  | .inr (j,true) => (fun k => if k = j then 1 else 0,1)

def objective (L : LP I J) : J → ℤ := (integerRow ⟨L.obj,0⟩).1

omit [DecidableEq J] in
theorem integer_sum (p : Point J) (y : J → ℚ) :
    ∑ j, ((integerRow p).1 j : ℚ) * y j = (denom p : ℚ) * ∑ j, p.r j * y j := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change (integral _ _ : ℚ) * _ = _
  rw [integral_eq ((denom_ok p).edge j),mul_assoc]

omit [DecidableEq J] in
theorem row_ok (p : Point J) (y : J → ℚ) :
    linear (integerRow p).1 (rvec y) ≤ ((integerRow p).2 : ℝ) ↔
      ∑ j, p.r j * y j ≤ p.mass := by
  have hd : (0:ℚ) < denom p := by exact_mod_cast (denom_ok p).pos
  have h : (∑ j, ((integerRow p).1 j : ℚ) * y j) ≤ ((integerRow p).2 : ℚ) ↔
      ∑ j, p.r j * y j ≤ p.mass := by
    rw [integer_sum,show ((integerRow p).2 : ℚ) = denom p * p.mass from
      integral_eq (denom_ok p).mass,mul_le_mul_iff_right₀ hd]
  simp only [linear,rvec]
  exact_mod_cast h

theorem bounds (L : LP I J) (u : J → ℝ) (h : satisfies (integerMatrix L) u) (j : J) :
    0 ≤ u j ∧ u j ≤ 1 := by
  have h₁ := h (.inr (j,false))
  have h₂ := h (.inr (j,true))
  simp [integerMatrix,linear,ite_mul] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem integerMatrix_ok (L : LP I J) (y : J → ℚ) :
    satisfies (integerMatrix L) (rvec y) ↔ Allowed L y := by
  constructor
  · intro h
    refine ⟨?_,fun i => (row_ok ⟨L.coeff i,L.rhs i⟩ y).mp (h (.inl i))⟩
    intro j
    have hh := bounds _ _ h j
    simp only [rvec] at hh
    exact_mod_cast hh
  rintro ⟨hb,hc⟩ (i|⟨j,b⟩)
  · exact (row_ok ⟨L.coeff i,L.rhs i⟩ y).mpr (hc i)
  have hj : (0:ℝ) ≤ y j ∧ (y j:ℝ) ≤ 1 := by exact_mod_cast hb j
  cases b <;> simp [integerMatrix,linear,rvec,ite_mul,hj]

omit [DecidableEq J] in
theorem objective_ok (L : LP I J) (x y : J → ℚ)
    (h : linear (objective L) (rvec x) ≤ linear (objective L) (rvec y)) :
    Value L x ≤ Value L y := by
  let p : Point J := ⟨L.obj,0⟩
  have h' : ∑ j, ((integerRow p).1 j : ℚ) * x j ≤ ∑ j, ((integerRow p).1 j : ℚ) * y j := by
    change linear (integerRow p).1 (rvec x) ≤ linear (integerRow p).1 (rvec y) at h
    simp only [linear,rvec] at h
    exact_mod_cast h
  rw [integer_sum,integer_sum] at h'
  exact le_of_mul_le_mul_left h' (by exact_mod_cast (denom_ok p).pos)

theorem optimum (L : LP I J) (h : ∃ y, Allowed L y) :
    ∃ u, Minimizes (integerMatrix L) (objective L) u := by
  let A := integerMatrix L
  have hl (c : J → ℤ) : Continuous (linear c) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hc : IsClosed {u | satisfies A u} := by
    apply isClosed_of_closure_subset
    intro u hu i
    exact closure_minimal (s:={u | satisfies A u}) (fun _ h => h i)
      (isClosed_le (hl (A i).1) continuous_const) hu
  have hk : IsCompact {u | satisfies A u} := by
    apply (isCompact_Icc (a:=(0 : J → ℝ)) (b:=1)).of_isClosed_subset hc
    exact fun u hu => ⟨fun j => (bounds _ _ hu j).1,fun j => (bounds _ _ hu j).2⟩
  obtain ⟨y,hy⟩ := h
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn ⟨rvec y,(integerMatrix_ok L y).mpr hy⟩
    (hl (objective L)).continuousOn
  exact ⟨u,hu,fun _ hw => isMinOn_iff.mp hmin _ hw⟩

end Poly.Matching.Linear
