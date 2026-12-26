import Lean.Replay

/-! # Replay the project declarations with the Lean kernel

Run after building with `lake env lean --run Replay.lean`.
The starting environment contains the external imports only. The replay
adds the project declarations to it, then checks for all final claims.
-/

open Lean

def libraries : Array Import := #[
  { module := `Mathlib.Algebra.BigOperators.Fin },
  { module := `Mathlib.Algebra.BigOperators.Group.Finset.Lemmas },
  { module := `Mathlib.Algebra.Group.Fin.Basic },
  { module := `Mathlib.Algebra.Order.BigOperators.Group.Finset },
  { module := `Mathlib.Algebra.Order.BigOperators.Ring.Finset },
  { module := `Mathlib.Algebra.Order.Field.Rat },
  { module := `Mathlib.Analysis.Convex.Topology },
  { module := `Mathlib.Analysis.LocallyConvex.Separation },
  { module := `Mathlib.Basic.Real.Basic },
  { module := `Mathlib.Combinatorics.SimpleGraph.Basic },
  { module := `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected },
  { module := `Mathlib.Combinatorics.SimpleGraph.DegreeSum },
  { module := `Mathlib.Combinatorics.SimpleGraph.Matching },
  { module := `Mathlib.Combinatorics.SimpleGraph.Tutte },
  { module := `Mathlib.Data.Finset.Sort },
  { module := `Mathlib.Data.List.GetD },
  { module := `Mathlib.Data.List.Rotate },
  { module := `Mathlib.Data.Nat.Bits },
  { module := `Mathlib.Data.Nat.Bitwise },
  { module := `Mathlib.Data.Rat.Cast.Order },
  { module := `Mathlib.Data.Rat.Defs },
  { module := `Mathlib.Logic.Embedding.Basic },
  { module := `Mathlib.Logic.Relation },
  { module := `Mathlib.Order.Lattice.Nat },
  { module := `Mathlib.Tactic },
  { module := `Mathlib.Tactic.Linarith },
  { module := `Mathlib.Tactic.NormNum },
  { module := `Mathlib.Tactic.Positivity },
  { module := `Mathlib.Tactic.Ring }
]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let external ← importModules libraries {}
  let target := (args.headD "Gap").toName
  let full ← importModules #[{ module := target }] {}
  let newDecls := full.constants.map₁.foldl (fun ds n ci =>
    if external.contains n then ds else ds.insert n ci) ({} : Std.HashMap Name ConstantInfo)
  let mut nThms : Nat := 0
  for (n, ci) in newDecls do
    match ci with
    | .axiomInfo _ => throw <| IO.userError s!"Unexpected project axiom {n}"
    | .thmInfo _ => nThms := nThms + 1
    | _ => pure ()
  IO.println s!"Found {newDecls.size} declarations, including {nThms} theorems and no new axioms."
  let claims := [`Gap.graphic_tsp_integrality_ratio, `Gap.graphic_tsp_floor,
                 `Gap.all_orders_ratio, `Gap.cover_rounding]
  for n in claims do
    unless newDecls.contains n do
      throw <| IO.userError s!"Missing theorem {n} in the replay input"
  IO.println s!"Replaying project declarations over the Mathlib imports of {target}."
  let checked ← external.toKernelEnv.replay newDecls
  for (n, ci) in newDecls do
    if let .thmInfo _ := ci then
      unless checked.find? n |>.isSome do
        throw <| IO.userError s!"Missing theorem {n} after replay"
  IO.println s!"Verified presence of all {nThms} theorems in the replayed environment."
  for n in claims do
    unless checked.find? n |>.isSome do
      throw <| IO.userError s!"Missing theorem {n} in the replay output"
    IO.println s!"Kernel replay passed for {n}"
