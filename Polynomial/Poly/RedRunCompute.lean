import Poly.EarPayFinal

/-! # Closing an adjacent terminal pair at an interior station

A terminal table gives one closed tour and one open walk. When its two
terminals are adjacent, one extra edge turns the open walk into a second
closed tour. The existing physical row checks discard invalid guesses.
-/
namespace Poly.Layout.Physical
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Weave Poly.Unlock Poly.Layout.Dispatch Poly.PrismCost
set_option maxHeartbeats 240000

def redJoin (z : Route × Rows) : Rows :=
  (List.range z.1.1.length).map fun i =>
    (List.range z.1.1.length).map fun j =>
      matrixEntry z.2 i j +
        (if j = z.1.2.2 then if i = z.1.2.1 then 1 else 0 else 0) +
        (if j = z.1.2.1 then if i = z.1.2.2 then 1 else 0 else 0)

theorem redJoin_time : ComputableInPolyTime redJoin (encPair ERoute ER) ER := by
  unfold redJoin matrixEntry ERoute encE ER EL
  polytime

def redPair (z : Route) : Trim.Pair :=
  let b := Bud.solve z
  (b.1,redJoin (z,b.2))

theorem redPair_time : ComputableInPolyTime redPair ERoute Trim.EP :=
  Bud.solve_time.fst'.prod (redJoin_time.comp ((id' (encIn:=ERoute)).prod Bud.solve_time.snd'))

end Poly.Layout.Physical
