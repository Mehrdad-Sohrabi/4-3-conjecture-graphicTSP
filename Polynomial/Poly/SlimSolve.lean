import Poly.SlimSolveBlocks

/-! # A deterministic polynomial-time graphic TSP algorithm on subcubic graphs

The machine recovers the blocks, computes an optimal support on each
large block, suppresses degree-two vertices, expands a short list of
even subgraphs, and returns a single closed walk. None of the data for
the intermediate graphs are supplied as input. -/

namespace Poly.Slim
open GraphicTSP GraphicTSP.Input Gap.Slots

/-- Each fixed threshold gives a uniform machine on all input sizes.
It also covers arbitrary blocks below the threshold and inputs for which
the doubled spanning tree already suffices. -/
theorem support_solver (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (solve k) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      Supported G k ∨ 3*(n:ℝ) ≤ 2*Gap.LP G + 1 →
      IsTourOutput G (solve k (graphInput G)) ∧
      ((solve k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  ⟨solve_machine k,fun _ hn hc h => solve_spec hn hc h⟩

theorem subcubic {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 4 ≤ n) (hc : G.Connected)
    (hd : ∀ x, (neigh G x).card ≤ 3) :
    IsTourOutput G (solve 0 (graphInput G)) ∧
    ((solve 0 (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  solve_spec hn hc (.inl (supported_of_subcubic hn hc hd 0))

/-- No bridgelessness, regularity, or LP support hypotheses are required. -/
theorem subcubic_solver :
    RunsInPolyTime encGraphInput encVertexList (solve 0) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      4 ≤ n → G.Connected → G.maxDegree ≤ 3 →
      IsTourOutput G (solve 0 (graphInput G)) ∧
      ((solve 0 (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  refine ⟨solve_machine 0,?_⟩
  intro n G _ hn hc hd
  apply subcubic hn hc
  intro x
  have h : neigh G x = G.neighborFinset x := by ext; simp
  rw [h,G.card_neighborFinset_eq_degree]
  exact (G.degree_le_maxDegree x).trans hd

end Poly.Slim
