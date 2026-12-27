import Poly.Uniform

/-!
Run with `lake env lean CheckRounding.lean` after the build.
This check states the result for *any* feasible point without using
`Gap.LP`, `Poly.Solves` or an external connectivity assumption in the claim.
-/
open GraphicTSP

theorem graphic_rounding_from_graph :
    ∃ A : GraphInput → List ℕ, RunsInPolyTime encGraphInput encVertexList A ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin n → ℝ),
        2 ≤ n → Gap.Feasible G x →
        IsTourOutput G (A (graphInput G)) ∧
        3 * ((A (graphInput G)).length : ℝ) ≤ 4 * Gap.cost x ∧
        (4 ≤ n → ((A (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.cost x - 1) / 3⌋) := by
  refine ⟨Poly.Uniform.algorithm, Poly.Uniform.polynomial, ?_⟩
  intro n G x hn hx
  have hc : 2 ≤ Fintype.card (Fin n) := by simpa
  have hg : G.Connected := (Gap.feasible_iff_connected hc).mp ⟨x, hx⟩
  obtain ⟨ht, hb⟩ := Poly.Uniform.ratio G hn hg
  refine ⟨ht, hb.trans (mul_le_mul_of_nonneg_left hx.LP_le (by norm_num)), ?_⟩
  intro h
  exact (Poly.Uniform.sharp G h hg).2.trans (Int.floor_mono (by linarith [hx.LP_le]))

#print axioms graphic_rounding_from_graph
