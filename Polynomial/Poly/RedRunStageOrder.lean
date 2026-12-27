import Poly.RedRunComplete

/-! # The orientation requirement with a single departure allowed at the intermediate vertex -/
namespace Poly.Layout.Physical.Remote

structure StageOrder {V : Type} (J : SimpleGraph V) (p q c x : V) (f : V → ℕ) : Prop where
  inj : Function.Injective f
  sink : ∀ i, i ≠ p → f p < f i
  below : ∀ i, i ≠ p → i ≠ q → ∃ j, J.Adj i j ∧ f j < f i
  above : ∀ i, i ≠ p → i ≠ q → i ≠ c → i ≠ x → ∃ j, J.Adj i j ∧ f i < f j
  middle : ∀ i j, J.Adj q i → J.Adj q j → f i < f q → f j < f q → i = j

end Poly.Layout.Physical.Remote
