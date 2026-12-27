import Poly.RedRunLeafDraft
import Poly.QuietLeafResult

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore


structure LeafPass (Z : Finset (Fin n)) (x y : Fin n) {E : Type} [Fintype E]
    (i j : E) (P : Fin n → Finset E) (A B : E → Fin n) : Prop where
  enter : B i = x
  leave : A j = y
  route : ∀ e, A e ∈ Z → (B e ∉ Z ↔ A e = y)
  pair : P y = exits A y
  size : (P y).card = 2

end Poly.Layout.Physical.Remote
