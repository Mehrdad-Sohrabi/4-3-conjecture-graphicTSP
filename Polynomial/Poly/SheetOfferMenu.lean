import Poly.SheetOfferBase
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

namespace Offer

section
variable {α : Type} {e : α ↪ List Bool} {j : α → Job} {W : α → Solution}
    {i : α → ℕ} {A : α → List ℕ}

set_option maxHeartbeats 1200000 in
theorem bundles_time : ComputableInPolyTime bundles (encList ESheet) (encList (encList ESheet)) := by
  unfold bundles
  polytime

set_option maxHeartbeats 1200000 in
theorem menu_time (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime i e encUnary) (ha : ComputableInPolyTime A e EL) :
    ComputableInPolyTime (fun a => menu (j a) (W a) (i a) (A a)) e (encList (encList ESheet)) := by
  have h := fst e ESheet
  have hm := sheets_time.comp ((hj.fst'.prod hw).prod hi)
  simp only [Function.comp_def] at hm
  have hn := checkedQuiet_time (hj.comp h) (hw.comp h) (hi.comp h) (ha.comp h) (snd e ESheet)
  have ht := filterWithInput (test:=fun a => checkedQuiet (j a) (W a) (i a) (A a)) hm hn
  have hb := bundles_time.comp ht
  simp only [Function.comp_def] at hb
  unfold menu
  exact hb

end
end Offer
end Poly.Layout.Physical.Remote
