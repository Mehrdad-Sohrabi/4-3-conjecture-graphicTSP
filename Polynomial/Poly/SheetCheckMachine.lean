import Poly.SheetCheckTime
import Poly.QuietCheckMachine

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

def checked (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (u : Sheet) :=
  Check.checkedBy checkedMatrix j w i D u

theorem checked_time {α : Type} {e : α ↪ List Bool} {j : α → Job} {W : α → Solution}
    {i : α → ℕ} {L : α → List ℕ} {u : α → Sheet}
    (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime i e encUnary) (hl : ComputableInPolyTime L e EL)
    (hu : ComputableInPolyTime u e ESheet) :
    ComputableInPolyTime (fun a => checked (j a) (W a) (i a) (L a) (u a)) e encBool := by
  have hm : Check.MatrixTime checkedMatrix :=
    checkedMatrix_time (fst (encPair ERecord ESheet) EP).fst' (fst _ _).snd'
      (snd (encPair ERecord ESheet) EP).fst' (snd (encPair ERecord ESheet) EP).snd'
  exact Check.checkedBy_time hm hj hw hi hl hu

end Poly.Layout.Physical.Remote
