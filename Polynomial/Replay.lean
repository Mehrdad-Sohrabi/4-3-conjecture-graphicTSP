import Lean.Replay

/-! # Replay the project declarations with the Lean kernel

Run after building with `lake env lean --run Replay.lean`.
The starting environment contains the external imports only. The replay
adds the project declarations to it, then checks for all final claims.
-/

open Lean

def libraries : Array Import := #[
  { module := `CslibFrontier.Computability.Complexity.Problems.LinearProgramming },
  { module := `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary },
  { module := `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership },
  { module := `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary },
  { module := `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd },
  { module := `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat },
  { module := `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length },
  { module := `CslibFrontier.Foundations.Data.Nat.BinarySize },
  { module := `CslibFrontier.Foundations.Data.Rat.Basic },
  { module := `GraphicTSP.Found.Graph.Bfs },
  { module := `GraphicTSP.Found.Graph.Blocks },
  { module := `GraphicTSP.Found.Graph.Euler },
  { module := `GraphicTSP.Found.Graph.EvenCover },
  { module := `GraphicTSP.Found.Input.PolyTime },
  { module := `GraphicTSP.Found.Join.MinJoin },
  { module := `GraphicTSP.Found.Join.TwoThirds },
  { module := `GraphicTSP.Found.Matching.Bin },
  { module := `GraphicTSP.Found.Matching.Edmonds.Correct },
  { module := `GraphicTSP.Found.PolyTime.Basic },
  { module := `GraphicTSP.Found.PolyTime.Enum },
  { module := `GraphicTSP.Found.PolyTime.Euler },
  { module := `GraphicTSP.Found.PolyTime.EvenCover },
  { module := `GraphicTSP.Found.PolyTime.Search },
  { module := `GraphicTSP.Found.Sol.Exact },
  { module := `GraphicTSP.Found.Sol.PolyTime },
  { module := `GraphicTSP.Found.Sol.Tour },
  { module := `GraphicTSP.Found.Spec },
  { module := `GraphicTSP.PolyTime },
  { module := `Mathlib.Algebra.Group.Fin.Basic },
  { module := `Mathlib.Analysis.Convex.Topology },
  { module := `Mathlib.Analysis.LocallyConvex.Separation },
  { module := `Mathlib.Combinatorics.SimpleGraph.Basic },
  { module := `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected },
  { module := `Mathlib.Combinatorics.SimpleGraph.DegreeSum },
  { module := `Mathlib.Combinatorics.SimpleGraph.Matching },
  { module := `Mathlib.Combinatorics.SimpleGraph.Tutte },
  { module := `Mathlib.Data.List.GetD },
  { module := `Mathlib.Data.List.NodupEquivFin },
  { module := `Mathlib.Data.Nat.Size },
  { module := `Mathlib.LinearAlgebra.Dimension.Constructions },
  { module := `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas },
  { module := `Mathlib.Logic.Equiv.Fin.Basic },
  { module := `Mathlib.SetTheory.Cardinal.Finite },
  { module := `Mathlib.Tactic },
  { module := `PaperLib.Optimization.LinearProgramming.EllipsoidComplexity },
  { module := `PaperLib.Optimization.LinearProgramming.EllipsoidLP },
  { module := `Std }
]

def main (_args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let external ← importModules libraries {}
  -- Read only the transitive project modules, without reimporting the
  -- external libraries into a second environment. Project files are
  -- standalone .oleans, without the module system's private parts.
  let mut todo : List Name := [`Poly, `Gap]
  let mut seen : NameSet := {}
  let mut newDecls : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let mod := todo.headD .anonymous
    todo := todo.drop 1
    if seen.contains mod then continue
    seen := seen.insert mod
    let (md, _) ← readModuleData (← findOLean mod)
    if md.isModule then throw <| IO.userError s!"Expected standalone module {mod}"
    for i in md.imports do
      if i.module.getRoot == `Poly || i.module.getRoot == `Gap then
        todo := i.module :: todo
    for ci in md.constants do
      if !external.contains ci.name then
        newDecls := newDecls.insert ci.name ci
  IO.println s!"Read {seen.size} project modules."
  let mut nThms : Nat := 0
  for (n, ci) in newDecls do
    match ci with
    | .axiomInfo _ => throw <| IO.userError s!"Unexpected project axiom {n}"
    | .thmInfo _ => nThms := nThms + 1
    | _ => pure ()
  IO.println s!"Found {newDecls.size} declarations, including {nThms} theorems and no new axioms."
  let claims := [`Poly.Uniform.solves, `Poly.Uniform.polynomial, `Poly.Uniform.sharp, `Poly.Uniform.ratio, `Poly.Uniform.approximation, `Poly.Uniform.uniform, `Poly.Layout.Physical.Remote.All.prepare_all, `Poly.Layout.Physical.Remote.All.trim_solution, `Poly.Layout.Physical.Remote.All.trim_time, `Poly.Layout.Physical.Remote.All.trim_block, `Poly.Layout.Physical.Remote.All.trim_settle, `Poly.Layout.Physical.Remote.All.available, `Poly.Layout.Physical.Remote.All.certify, `Poly.Layout.Physical.Remote.All.approve, `Poly.Layout.Physical.Remote.All.wins, `Poly.Layout.Physical.Remote.All.each_price, `Poly.Layout.Physical.Remote.All.trimTests_time, `Poly.Layout.Mandate.Oriented.discount, `Poly.Layout.Mandate.Oriented.to_root, `Poly.Layout.Mandate.Oriented.rebate, `Poly.Layout.Mandate.Oriented.settle_list, `Poly.Layout.Mandate.leaf_passage, `Poly.Layout.Physical.Remote.red_complete, `Poly.Layout.Physical.Remote.earned_draft, `Poly.Layout.Physical.Remote.earned_leaf, `Poly.Layout.Physical.Remote.live_quiet, `Poly.Layout.Physical.Remote.win_from_sheet, `Poly.all_sizes, `Poly.Layout.Dispatch.layout_machine, `Poly.Layout.Dispatch.layout_correct, `Poly.Layout.Dispatch.layout_grouped, `Poly.Layout.Dispatch.layout_allocated, `Poly.Layout.Mandate.outcome, `Poly.Layout.Mandate.regular_price, `Poly.Layout.Mandate.circle_alternative, `Poly.Layout.Physical.hybrid, `Poly.Layout.Physical.internal_hybrid, `Poly.Layout.Physical.strict_income, `Poly.Layout.Physical.regular, `Poly.Layout.Physical.Normal.difficult, `Poly.Weave.Hybrid.machine, `Poly.Weave.Hybrid.bounds, `Poly.Weave.Hybrid.pair_state, `Poly.Weave.Hybrid.strict_pair, `Poly.Weave.Hybrid.weak_pair, `Poly.Unlock.supply_machine, `Poly.Unlock.quiet_supply, `Poly.Unlock.Bud.leaf_machine, `Poly.Unlock.Basic.weak_machine, `Poly.Expanded.algorithm, `Poly.BlockAlgorithm.algorithm, `Poly.BlockAlgorithm.regular_block, `Poly.BlockAlgorithm.from_local_prices, `Poly.Combined.algorithm, `Poly.Combined.regular_block, `Poly.Combined.from_local_prices, `Poly.Layout.Physical.paid_pair, `Poly.Layout.Physical.pooled_pairs, `Poly.Layout.Physical.PairFamily.funded, `Poly.Layout.Physical.hard_circle_income, `Poly.Layout.Physical.pivot_invoice, `Poly.Layout.Physical.individual, `Poly.Layout.Physical.unpaid, `Poly.Layout.Physical.every_root, `Poly.Combined.failure, `Poly.Combined.guaranteed, `Poly.Combined.forced, `Poly.Combined.all_graphs, `Poly.Combined.subcubic, `Poly.Combined.exclusion_suffices, `Poly.Unlock.Patches.solve_machine, `Poly.Unlock.Patches.ready, `Poly.Unlock.Patches.quiet, `Poly.Unlock.Patches.from_rows, `Poly.Unlock.Patches.run_machine, `Poly.Layout.Physical.no_hard_circle, `Poly.Layout.Physical.ring_three_fixed, `Poly.Layout.Physical.ring_run_supply, `Poly.Layout.Physical.ring_branch, `Poly.Layout.Physical.triple_due, `Poly.Layout.Physical.root_shape, `Poly.Layout.Physical.unique_block, `Poly.Layout.Physical.Loans.pool, `Poly.Layout.Physical.Loans.discount, `Poly.Layout.Physical.Loans.exact_test, `Poly.Layout.Physical.loans_bound, `Poly.Layout.Physical.innerLoans_bound, `Poly.Layout.Physical.internal_rows, `Poly.Layout.Physical.internal_pool_rows, `Poly.Layout.Physical.closed_rows, `Poly.Layout.Physical.three_saturated, `Poly.Layout.Physical.three_inputs, `Poly.Layout.Physical.internal_trio, `Poly.Layout.Physical.trio_base, `Poly.Layout.Physical.pivot_adjacent, `Poly.Layout.Physical.RingOffer.due, `Poly.Layout.Physical.price_without_gap, `Poly.Layout.Physical.clear_internal, `Poly.Layout.Physical.written_unique, `Poly.Layout.Physical.blocked_at, `Poly.Layout.Physical.simultaneous, `Poly.Layout.Physical.closed_tight, `Poly.Layout.Physical.pay_limit, `Poly.Layout.Physical.clear_paid, `Poly.Layout.Physical.collision, `Poly.Layout.Physical.collision_paid, `Poly.Layout.Physical.protected_level, `Poly.Layout.Physical.protected_pool, `Poly.Layout.Physical.blocked_root_orbit, `Poly.Layout.Physical.protected_block, `Poly.Layout.Physical.blocked_shortfall, `Poly.Layout.Physical.two_rows, `Poly.Layout.Physical.two_credit, `Poly.Layout.Physical.odd_income_one, `Poly.Layout.Physical.odd_income_two, `Poly.Layout.Physical.center_rows, `Poly.Layout.Physical.two_colored, `Poly.Layout.Physical.pivot_hit, `Poly.Layout.Physical.pivot_cut, `Poly.Layout.Physical.pivot_single, `Poly.Layout.Physical.pivot_simultaneous, `Poly.Layout.Physical.arm_free, `Poly.Layout.Physical.armScript_time, `Poly.Layout.Physical.arm_reassigned, `Poly.Layout.Physical.armTrials_time, `Poly.Layout.Physical.arm_iff, `Poly.Layout.Physical.ArmPay.pool, `Poly.Layout.Physical.ArmPay.need_discount, `Poly.Layout.Physical.ArmPay.direct, `Poly.Layout.Physical.ArmPay.trials_bound, `Poly.Layout.Physical.ArmPay.classified, `Poly.Layout.Physical.ArmPay.failure, `Poly.Layout.Physical.ArmPay.difficult, `Poly.Layout.Physical.ArmPay.safe, `Poly.Combined.ring_failure, `Poly.CycleRun.trio_invoice, `Poly.CycleRun.trio_invoice_only, `Poly.Layout.EarPay.ordered_balanced, `Poly.Layout.Dispatch.layout_arm_allocation, `Poly.Layout.Mandate.branch_pivot, `Poly.Transfers.algorithm, `Poly.Transfers.subcubic, `Poly.Transfers.from_local_prices, `Poly.Transfers.necessary, `Poly.Transfers.certified, `Poly.Transfers.family, `Poly.Transfers.from_exclusion, `Poly.ArmSolver.algorithm, `Poly.ArmSolver.subcubic, `Poly.ArmSolver.from_local_prices, `Poly.ArmSolver.necessary, `Poly.ArmSolver.certified, `Poly.ArmSolver.family, `Poly.ArmSolver.from_exclusion, `Poly.Red.selected, `Poly.Red.Easy.credit, `Poly.Red.Shape.physical, `Poly.Red.menu, `Poly.PrismCost.strict, `Gap.Source.Components.dispatch, `Gap.Source.Components.selected, `Poly.Program.reduction, `Poly.Program.Lists.reduction, `Poly.Result.algorithm, `Poly.Result.subcubic, `Poly.Result.complete, `Poly.Slim.subcubic_solver, `Poly.Slim.simple, `Poly.Slim.Fork.single_exception,
                 `Poly.Slim.Fork.mixed_solver, `Poly.Slim.Near.solver, `Poly.Layout.first_spec,
                 `Poly.Residual.masked_scripts, `Poly.Residual.masks, `Poly.Bipolar.bipolar,
                 `Poly.Outer.Direct.script_solve, `Poly.PackingMasks.bounds, `Poly.Layout.route_spec,
                 `Poly.Cubic.bridgeless, `Poly.Block.Family.mixed_blocks,
                 `Poly.Block.Matrix.reduce, `Poly.Block.Reports.all_blocks,
                 `Poly.Block.Matrix.list_reduction, `Poly.Block.Pieces.piece_reduction,
                 `Poly.Kernel.kernel_profit, `Poly.Matching.Graph.lemma_2_1,
                 `Poly.Cut.factors_spec, `Gap.graphic_tsp_integrality_ratio, `Gap.graphic_tsp_floor,
                 `Gap.all_orders_ratio, `Gap.cover_rounding]
  for n in claims do
    unless newDecls.contains n do
      throw <| IO.userError s!"Missing theorem {n} in the replay input"
  IO.println s!"Replaying project declarations over the external imports of Poly and Gap."
  (← IO.getStdout).flush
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
