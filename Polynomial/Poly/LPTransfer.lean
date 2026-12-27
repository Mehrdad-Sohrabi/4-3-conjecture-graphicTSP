import Poly.LPRender

/-! Optimization, including the real lower bound needed for the rational solver. -/
namespace Poly.Face
open Finset Matrix Cslib.Complexity

variable {I J : Type} {m n : ℕ} [Fintype J]
variable (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) (c : J → ℤ)

theorem objective_input (w : J → ℝ) :
    (∑ j : Fin n, ((coeffs e c).getD j.val 0 : ℝ) * (w ∘ e) j) = linear c w := by
  rw [linear_eq]
  simp [Function.comp_def]

theorem render_bdd (h : ∃ u, Minimizes A c u) :
    BddBelow ((fun x : Fin n → ℝ => ∑ j : Fin n, ((coeffs e c).getD j.val 0 : ℝ) * x j) ''
      {x : Fin n → ℝ | sat (render r e A) x}) := by
  obtain ⟨u,_,hmin⟩ := h
  refine ⟨linear c u,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (hmin _ ((render_sat r e A x).mp hx)).trans_eq (linear_eq e c x).symm

theorem render_min (w : List ℚ)
    (h : (LPFeasibility.matrix (render r e A) n).map (Int.cast : ℤ → ℚ) *ᵥ
      (fun j : Fin n => w.getD j.val 0) ≤
        fun i => (LPFeasibility.rhs (render r e A) i : ℚ))
    (hmin : ∀ x : Fin n → ℝ, sat (render r e A) x →
      (∑ j : Fin n, ((coeffs e c).getD j.val 0 : ℝ) * (w.getD j.val 0 : ℝ)) ≤
        ∑ j : Fin n, ((coeffs e c).getD j.val 0 : ℝ) * x j) :
    Minimizes A c (rvec (decodeQ e w)) := by
  refine ⟨(render_sat _ _ _ _).mp (sat_rat h),?_⟩
  intro u hu
  have hm := hmin (u ∘ e) ((render_input r e A u).mpr hu)
  rw [linear_eq_q,objective_input] at hm
  exact hm

end Poly.Face
