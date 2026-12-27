import Poly.CutWidth

namespace Poly.Slim
open GraphicTSP Poly.Cut Finset

structure Data (G : MGraph) (x : G.Edge → ℝ) : Prop where
  pos : ∀ e, 0 < x e
  cap : ∀ e, x e ≤ 1
  cut : ∀ A, Proper G A → 2 ≤ ∑ e ∈ delta G A, x e
  tight : ∀ e, ∃ A : Finset ℕ, e ∈ delta G A ∧ (∑ f ∈ delta G A, x f) = 2

end Poly.Slim
