import Poly.DualRunTime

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
open Mandate.Two

def dualInput (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) :=
  Mandate.instanceFor (Outer.Pruned.shrink (graph j.1 w.1) D) (row (fibers j.1.2) i)
    (physicalRanks j.1.2 w) false

def canDualWith (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (bonus : ℕ) : Bool :=
  i != j.2 && !(offers (dualInput j w i D) (allowance j.1.2 i + bonus)).isEmpty

def dualTicketsWith (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (bonus : ℕ) : Rows :=
  let p := dualInput j w i D
  let R := Mandate.requests p.1.1 (choices p (allowance j.1.2 i + bonus))
  R.map fun t => t.map fun l => (Outer.Pruned.keep (graph j.1 w.1) D).getD l 0

def canDual (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) : Bool := canDualWith j w i D 0

def dualTickets (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) : Rows := dualTicketsWith j w i D 0

variable {α : Type} {e : α ↪ List Bool} {j : α → Job} {W : α → Solution}
    {I c : α → ℕ} {D : α → List ℕ}

theorem dualInput_time (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) (hd : ComputableInPolyTime D e EL) :
    ComputableInPolyTime (fun x => dualInput (j x) (W x) (I x) (D x)) e Mandate.EI := by
  have hg := graph_time.comp (hj.fst'.prod hw.fst')
  have hr := ranks_time hj.fst'.snd' hw
  have ht := reduce_time hg hd
  have hs := row_time (fibers_time.comp hj.fst'.snd') hi
  exact (ht.prod hr).prod (hs.prod (const false))

theorem canDualWith_time (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) (hd : ComputableInPolyTime D e EL)
    (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun x => canDualWith (j x) (W x) (I x) (D x) (c x)) e encBool := by
  have hp := dualInput_time hj hw hi hd
  have ha := allowance_time hj.fst'.snd' hi
  unfold canDualWith
  fun_prop

theorem dualTicketsWith_time (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) (hd : ComputableInPolyTime D e EL)
    (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun x => dualTicketsWith (j x) (W x) (I x) (D x) (c x)) e ER := by
  have hg := graph_time.comp (hj.fst'.prod hw.fst')
  have hp := dualInput_time hj hw hi hd
  have ha := allowance_time hj.fst'.snd' hi
  apply undo_time hg hd
  apply Mandate.requests_time hp.fst'.fst'
  apply choices_time hp
  fun_prop

theorem canDual_time (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) (hd : ComputableInPolyTime D e EL) :
    ComputableInPolyTime (fun x => canDual (j x) (W x) (I x) (D x)) e encBool :=
  canDualWith_time hj hw hi hd (const 0)

theorem dualTickets_time (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) (hd : ComputableInPolyTime D e EL) :
    ComputableInPolyTime (fun x => dualTickets (j x) (W x) (I x) (D x)) e ER :=
  dualTicketsWith_time hj hw hi hd (const 0)

end Poly.Layout.Physical.Remote
