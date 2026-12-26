import Gap
import Lean.Util.CollectAxioms
open Lean

/-!
Audit all theorem declarations imported from the project, including internal
theorems generated during compilation. Reject any additional axioms.
-/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theoremNames : NameSet := {}
  let mut imported : NameSet := {}
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Gap).isPrefixOf mod || (`GraphicTSP).isPrefixOf mod do continue
    imported := imported.insert mod
    for ci in data.constants do
      if let .axiomInfo _ := ci then throwError "Unexpected axiom {ci.name} in {mod}"
      unless ci.isTheorem do continue
      theoremNames := theoremNames.insert ci.name
      for ax in (← collectAxioms ci.name) do
        unless allowed.contains ax do
          throwError "{ci.name} depends on an unexpected axiom {ax}"
        seen := seen.insert ax
  for n in #[`Gap.graphic_tsp_tour, `Gap.graphic_tsp_floor, `Gap.all_orders_ratio,
             `Gap.graphic_tsp_integrality_ratio, `Gap.graphic_tsp_strict, `Gap.Theta.optima,
             `Gap.Theta.approach, `Gap.cover_rounding] do
    unless theoremNames.contains n do throwError "Final declaration not audited: {n}"
  unless imported.toList.length == 697 do throwError "Unexpected module count {imported.toList.length}"
  logInfo m!"Checked {theoremNames.toList.length} theorems across {imported.toList.length} project modules."
  logInfo m!"Axioms used: {seen.toList}"
