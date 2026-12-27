import Gap.EarGuardCorner

/-! # A pair at one prescribed corner plus a free exit elsewhere -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)

def ProtectedTriple (k : C.Piece) := X.Down k ∧ C.RingMember k ∧
  ∃ e d f : X.Wire, X.outs k = {e,d,f} ∧ e ≠ d ∧ X.a e = X.a d ∧ X.a e ≠ X.a f ∧
    X.a e ∈ C.fixedSites k

end Gap.Ear.Wiring
