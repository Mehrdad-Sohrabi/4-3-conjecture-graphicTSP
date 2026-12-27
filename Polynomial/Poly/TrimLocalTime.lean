import Poly.TrimLocal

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
section
variable {α : Type} {e : α ↪ List Bool} {j : α → Job} {W : α → Solution}
    {I : α → ℕ} {D : α → List ℕ}

theorem reduce_time {H : α → MGraph} (hh : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime D e EL) :
    ComputableInPolyTime (fun x => Outer.Pruned.shrink (H x) (D x)) e encMGraph := by
  unfold Outer.Pruned.shrink Outer.Pruned.keep Outer.indices MGraph.endsN EL at *
  polytime

theorem undo_time {H : α → MGraph} {R : α → Rows} (hh : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime D e EL) (hr : ComputableInPolyTime R e ER) :
    ComputableInPolyTime (fun x => (R x).map fun t => t.map fun i =>
      (Outer.Pruned.keep (H x) (D x)).getD i 0) e ER := by
  unfold Outer.Pruned.keep Outer.indices ER EL at *
  polytime

theorem canTrim_time (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) (hd : ComputableInPolyTime D e EL) :
    ComputableInPolyTime (fun x => canTrim (j x) (W x) (I x) (D x)) e encBool := by
  have hg := graph_time.comp (hj.fst'.prod hw.fst')
  have hr := ranks_time hj.fst'.snd' hw
  unfold canTrim
  apply enough_time
  · apply quote_time _ hj.fst'.snd' hr hj.snd' hi
    exact reduce_time hg hd
  exact allowance_time hj.fst'.snd' hi

theorem localTickets_time (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hd : ComputableInPolyTime D e EL) :
    ComputableInPolyTime (fun x => localTickets (j x) (W x) (D x)) e ER := by
  have hg := graph_time.comp (hj.fst'.prod hw.fst')
  have hr := ranks_time hj.fst'.snd' hw
  have hk : ComputableInPolyTime (fun x => Outer.Pruned.shrink (graph (j x).1 (W x).1) (D x)) e encMGraph := by
    exact reduce_time hg hd
  have ht := Mandate.requests_time hk (batch_time hk hj.fst'.snd' hr hj.snd')
  exact undo_time hg hd ht

end

end Poly.Layout.Physical.Remote
