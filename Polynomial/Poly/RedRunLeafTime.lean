import Poly.RedRunLeafChoice
import Poly.RedRunStageDraft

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
variable {α : Type} {e : α ↪ List Bool} {j : α → Job} {W : α → Solution}
    {I t : α → ℕ} {z : α → Quadruple}

@[fun_prop] theorem leafInput_time (hj : ComputableInPolyTime j e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun x => leafInput (j x) (W x) (I x)) e Mandate.EI := by
  have hg := graph_time.comp (hj.fst'.prod hw.fst')
  have hr := ranks_time hj.fst'.snd' hw
  have hs := row_time (fibers_time.comp hj.fst'.snd') hi
  exact (hg.prod hr).prod (hs.prod (const false))

@[fun_prop] theorem leafOffers_time (hj : ComputableInPolyTime j e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun x => leafOffers (j x) (W x) (I x)) e (encList EQuadruple) := by
  have ha := allowance_time hj.fst'.snd' hi
  unfold leafOffers
  fun_prop

@[fun_prop] theorem leafTickets_time (hj : ComputableInPolyTime j e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary)
    (hz : ComputableInPolyTime z e EQuadruple) :
    ComputableInPolyTime (fun x => leafTickets (j x) (W x) (I x) (z x)) e ER := by
  have hp := leafInput_time hj hw hi
  apply Mandate.requests_time hp.fst'.fst'
  unfold ER EL
  fun_prop

@[fun_prop] theorem leafRank_time (hj : ComputableInPolyTime j e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary)
    (hz : ComputableInPolyTime z e EQuadruple) (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => leafRank (j x) (W x) (I x) (z x) (t x)) e encUnary :=
  weight_time (graph_time.comp (hj.fst'.prod hw.fst')) (row_time (fibers_time.comp hj.fst'.snd') hi) hz ht

end Poly.Layout.Physical.Remote
