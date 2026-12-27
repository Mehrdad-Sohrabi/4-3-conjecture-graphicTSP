import Poly.AllTicket
import Poly.RedRunLeafPrize
import Poly.TrimSupported
import Poly.OrderDraft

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

namespace All

def Plans (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) (P : Fin n → Finset X.Wire) :=
  let j := job d C r
  let u := name d C k
  let D := All.pickList d C w r k
  let L := patches j w u
  (Remote.Offer.Pages j w u D L ∧
    Mandate.Draft G (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
      (fiber k) X.level (decide (k = r)) (limit r k + 2 * L.length)
      (Outer.Pruned.restrict (encoding h hw) D P)) ∨
  (D = [] ∧ k ≠ r ∧ ∃ s, L = [s] ∧ ∃ (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire),
    LeafSheetSpec h hw k Z x y i j s ∧ ∃ F A B,
      LeafWork X r k F P A B ∧ LeafPass Z x.val y.val i j P A B)

end All

end Poly.Layout.Physical.Remote
