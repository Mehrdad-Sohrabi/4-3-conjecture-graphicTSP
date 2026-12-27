import Lean
import Poly
import Gap

/-! Check all declarations introduced by the two research libraries, including
private declarations. The scope is determined by the source module, rather
than by the namespace of a declaration. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut theorems : Nat := 0
  let mut proofCount : Nat := 0
  let mut declarations : Nat := 0
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for (name, info) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Poly).isPrefixOf mod || (`Gap).isPrefixOf mod do continue
    declarations := declarations + 1
    match info with
    | .axiomInfo _ => throwError "Unexpected project axiom {name}"
    | .thmInfo _ =>
        theorems := theorems + 1
        if (`Poly).isPrefixOf mod then proofCount := proofCount + 1
        for ax in (← collectAxioms name) do
          unless allowed.contains ax do throwError "Theorem {name} depends on {ax}"
    | _ => pure ()
  unless theorems > 0 && proofCount > 0 do throwError "No local theorems"
  logInfo m!"Checked {declarations} declarations from Gap and Poly. No new axioms."
  logInfo m!"All {theorems} theorems passed the axiom check, including {proofCount} in Poly."
  logInfo m!"Permitted dependencies are propext, Classical.choice and Quot.sound."
