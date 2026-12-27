import Poly.RedRunBill
import Poly.RelayStandard

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}

theorem redCoreFits : Fits redCoreStation :=
  fun a => ⟨rfl,rfl,redCoreStation_include a⟩

theorem include_core {z : ℝ} (h : Recorded d C)
    (he : RedCoreEarns d X w v l k z) : Collect redCoreStation d X w v l k z := by
  let t : Desk := (((graphInput G,d),w),name d C k)
  exact ArcHost.lift h (redCoreFits t).1 he

theorem collect_dual_small (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) (hp : RingDual X k P)
    (hs : (activeVertices X k).card ≤ 2) :
    Collect redCoreStation d X w v l k (limit r k) :=
  include_core h (red_dual_small h hw hm hv hz ha ho hp hs)

end Poly.Layout.Physical.Remote
