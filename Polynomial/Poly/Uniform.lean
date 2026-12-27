import Poly.AllConclusion
import Poly.AllProof
import Poly.AllSizes
import Gap.FourThirds

/-! # A uniform polynomial-time algorithm for graphic TSP

The program consumes only the graph encoding. The LP optimum and cover
witnesses occur in the guarantee, never as auxiliary inputs.
-/
namespace Poly.Uniform
open GraphicTSP GraphicTSP.Input
open Poly.Layout.Physical.Remote
open Poly.Block Poly.Block.Matrix Poly.Residual Poly.Layout.Physical

/-- One fixed function on encoded simple graphs. -/
def algorithm : GraphInput → List ℕ := All.trimTour

/-- The sharp graphic subtour bound together with the binary multitape
Turing machine time and space bound. -/
theorem solves : Poly.Solves algorithm :=
  All.trim_solution All.prepare_all

theorem polynomial : RunsInPolyTime encGraphInput encVertexList algorithm :=
  solves.1

theorem sharp {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 4 ≤ n) (hg : G.Connected) :
    IsTourOutput G (algorithm (graphInput G)) ∧
    ((algorithm (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  solves.2 G hn hg

theorem ratio {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (hg : G.Connected) :
    IsTourOutput G (algorithm (graphInput G)) ∧
    3 * ((algorithm (graphInput G)).length : ℝ) ≤ 4 * Gap.LP G := by
  exact Poly.all_sizes (M:=supply (Matrix.select (both 0 (All.trimTests redCoreStation)))) solves G hn hg

theorem approximation {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (hg : G.Connected) :
    IsTourOutput G (algorithm (graphInput G)) ∧
    3 * ((algorithm (graphInput G)).length : ℝ) ≤ 4 * Gap.tsp G := by
  obtain ⟨ht,hb⟩ := ratio G hn hg
  exact ⟨ht,hb.trans (mul_le_mul_of_nonneg_left (Gap.LP_le_tsp hg) (by norm_num))⟩

theorem uniform :
    ∃ A : GraphInput → List ℕ, RunsInPolyTime encGraphInput encVertexList A ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
        IsTourOutput G (A (graphInput G)) ∧
        ((A (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  ⟨algorithm,solves⟩

end Poly.Uniform
