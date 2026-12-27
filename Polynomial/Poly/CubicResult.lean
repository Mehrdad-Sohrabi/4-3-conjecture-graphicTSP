import Poly.CubicTour
import Poly.CutSimple

/-! # End-to-end polynomial time on every simple bridgeless cubic graph -/
namespace Poly.Cubic
open GraphicTSP Turing.MultiTapeTM

theorem bridgeless :
    RunsInPolyTime encGraphInput encVertexList solve ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      (ofSimpleGraph G).IsCubic → (ofSimpleGraph G).IsBridgeless →
      IsTourOutput G (solve (graphInput G)) ∧
      3 * (solve (graphInput G)).length + 4 ≤ 4 * n ∧
      ((solve (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  refine ⟨machine,?_⟩
  intro n G hn hc h3 hb
  have h := isSimpleConn_ofSimpleGraph (by omega) hc
  have hu : Cut.Kernel (ofSimpleGraph G) := ⟨h.1.1,h3,Cut.from_bridgeless hb,h.2.2⟩
  exact guaranteed hn hc hu (Cut.simple_credit hu h.1 (by rwa [card_ofSimpleGraph]))

end Poly.Cubic
