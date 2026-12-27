import Poly.RedRunLeafSearch
import Poly.QuietLeafPassMachine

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


open Mandate.Staged
def canLeaf (j : Job) (w : Solution) (k : ℕ) := LeafSearch.ok checkedLeafPass j w k

def leafAward (j : Job) (w : Solution) (k : ℕ) :=
  (LeafSearch.result checkedLeafPass j w k).2

def leafRows (j : Job) (w : Solution) (k : ℕ) :=
  leafTickets j w k (LeafSearch.result checkedLeafPass j w k).1

variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution}
    {I : α → ℕ}

theorem leaf_test_time : LeafSearch.Time checkedLeafPass := by
  have l := fst (encPair EJob ESol) (encPair encUnary LeafSearch.EEntry)
  have h := snd (encPair EJob ESol) (encPair encUnary LeafSearch.EEntry)
  exact checkedLeafPass_time l.fst' l.snd' h.fst' h.snd'.fst' h.snd'.snd'

@[fun_prop] theorem canLeaf_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => canLeaf (J a) (W a) (I a)) e encBool :=
  LeafSearch.ok_time leaf_test_time hj hw hi

@[fun_prop] theorem leafAward_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => leafAward (J a) (W a) (I a)) e ESheet :=
  (LeafSearch.result_time leaf_test_time hj hw hi).snd'

@[fun_prop] theorem leafRows_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => leafRows (J a) (W a) (I a)) e ER :=
  leafTickets_time hj hw hi (LeafSearch.result_time leaf_test_time hj hw hi).fst'

end Poly.Layout.Physical.Remote
