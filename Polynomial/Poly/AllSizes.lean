import Poly.Finish
import Gap.Connected
namespace Poly

open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime


/-- The ordinary ratio bound also covers the two smaller nontrivial orders.
The sharper floor involving LP - 1 is only claimed from order four. -/
theorem all_sizes {M : GraphInput → Menu} (h : Solves (fromMenu M))
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (hg : G.Connected) :
    IsTourOutput G (fromMenu M (graphInput G)) ∧
    3 * ((fromMenu M (graphInput G)).length : ℝ) ≤ 4 * Gap.LP G := by
  by_cases hh : 4 ≤ n
  · obtain ⟨ho,hc⟩ := h.2 G hh hg
    rw [Int.le_floor] at hc
    push_cast at hc
    exact ⟨ho,by linarith⟩
  have hc : 2 ≤ Fintype.card (Fin n) := by simpa
  have hl := Gap.card_le_LP hc ((Gap.feasible_iff_connected hc).mpr hg)
  rw [Fintype.card_fin] at hl
  obtain ⟨ho,hb,_⟩ := finish_spec hn hg (M (graphInput G))
  have ht : 3 * ((fromMenu M (graphInput G)).length : ℝ) ≤ 4 * (n : ℝ) := by
    exact_mod_cast (show 3 * (finish (graphInput G,M (graphInput G))).length ≤ 4 * n by omega)
  exact ⟨ho,ht.trans (by gcongr)⟩

end Poly

