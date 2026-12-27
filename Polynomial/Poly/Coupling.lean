import Poly.CoupleFinal
import Poly.CouplePrimitive
import Poly.CoupleSmall
import Poly.CoupleRingTime

/-!
# Polynomial-time list coupling and terminal witnesses

* `Poly.Coupling.correct` proves exact marginals, compatibility and
  sparse support. `Machine.couple_with_input` is its machine bound for
  arbitrary encoded rows and computed boundary tests.
* `Side.couple_two` and `Side.couple_three` prove additivity on actual
  labelled 2-factors. `joined_marginals` handles edge labels.
* `Physical.dummy_from_factors` and `Physical.hub_from_factors` prove
  the price and parity guarantees from subdivided factors and the
  cycle potential. `Physical.dummy_machine` and `Physical.hub_machine`
  certify construction and compression on the two boundary types.
* `Stack.Bits.solveTwo_machine` and `Stack.Bits.solveThree_machine` cover
  the whole postfix evaluator, physical edge expansion, doubled quotient
  tree, and minimum scans. The corresponding `solveTwo_charged` and
  `solveThree_charged` theorems take leaf estimates, cut geometry and
  physical representation data. `Stack.Bits.primitive_leaf` converts
  the internal cost estimate into the required leaf estimate.
* `Ring.repair_correct`, `Ring.program_eq` and `Ring.program_machine`
  give the adjacent-terminal algorithm on binary-labelled matrices.
-/
