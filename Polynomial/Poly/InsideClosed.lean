import Poly.InsidePay
import Poly.MarkRimPay

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

theorem closed_rows (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (hz : Outer.Bundled (encoding h hw) P l)
    (he : X.Outlet k) (ord : C.Ordinary k) {z : ℝ}
    (hc : Mandate.ClosedSite X k z) : InnerEarns d X w v l k z := by
  let B := (encoding h hw).row l
  let R := rowAt G d w v l
  let u := rawStation (graphInput G,d) w (name d C k)
  have hb : Accounts.Law X.a X.b (weight l) B := (order_independent X).symm.law hz.accounts
  have hx (i) : Tracks X (fun e => B i (.inr e)) (R i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hp (i) : Permitted G (fiber k) v X.level (R i) u :=
    permit (hx i) rfl (room_inside h k) (ho k)
      (.inr (first_exit h hw ho (card_pos.mp (by rw [out_card]; exact he.2))))
  exact Mandate.closed_earns hx hp hb he hc ord (room_inside h k) (room_full h k) (packing_codes h)

end Poly.Layout.Physical
