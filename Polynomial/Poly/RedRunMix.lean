import Poly.RedRunCounter

/-! # An exit pair and a separate interior signal on protected triples -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


def redMerge (d : Record) (A B : Rows) :=
  (List.range (order d)).map fun i =>
    if (row A i).isEmpty then row B i else row A i

noncomputable def redReq (A B : Fin n → Finset X.Wire) (v : Fin n) :=
  if A v = ∅ then B v else A v

theorem redMerge_time {α : Type} {e : α ↪ List Bool} {d : α → Record}
    {A B : α → Rows} (hd : ComputableInPolyTime d e ERecord)
    (ha : ComputableInPolyTime A e ER) (hb : ComputableInPolyTime B e ER) :
    ComputableInPolyTime (fun a => redMerge (d a) (A a) (B a)) e ER := by
  unfold redMerge ER
  fun_prop

theorem red_merge_req {Q : Fin n → Finset X.Wire} {A B : Rows}
    (h : Recorded d C) (hw : Written d C X w)
    (ha : Outer.Requests (encoding h hw) A P)
    (hb : Outer.Requests (encoding h hw) B Q) :
    Outer.Requests (encoding h hw) (redMerge d A B) (redReq (X:=X) P Q) := by
  constructor
  intro i e
  have ht : (tape h hw).Lists (row A i.val) (P i) := ha.mem i
  change e ∈ row (redMerge d A B) i.val ↔ _
  simp only [redMerge,order_eq h,row_range,redReq,List.isEmpty_iff,(tape h hw).empty_iff ht]
  split
  · exact hb.mem i e
  exact ha.mem i e

def redTripleScript (j : Job) (w : Solution) : Script :=
  let s := redScript j w
  let T := redMerge j.1.2 (gates (j.1,w)) (innerGates (j.1,w))
  ((s.1.1,distribute j.1.2 (redTripleNames j w) T s.1.2),s.2)

theorem redTripleScript_time :
    ComputableInPolyTime (fun a : Job × Solution => redTripleScript a.1 a.2) EWJob encScript := by
  have hp := (fst EJob ESol).fst'
  have hg := gates_time.comp (hp.prod (snd EJob ESol))
  have hi := innerGates_time.comp (hp.prod (snd EJob ESol))
  have ht := redMerge_time hp.snd' hg hi
  exact (redScript_time.fst'.fst'.prod
    (distribute_time hp.snd' redTripleNames_time ht redScript_time.fst'.snd')).prod
      redScript_time.snd'

def ThreeCalls (X : Wiring C.packing G) (k : C.Piece) :=
  (X.outs k).card = 3 ∧ (activeVertices X k).card = 2

def RingReady (X : Wiring C.packing G) (k : C.Piece) (P : Fin n → Finset X.Wire) :=
  (activeVertices X k = ∅ ∧ GateAt X P k) ∨
  (ThreeCalls X k ∧ ∃ T, GateAt X T k ∧ ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i) ∨
  (activeVertices X k ≠ ∅ ∧ ¬ThreeCalls X k ∧ ∀ i ∈ fiber k, P i = X.requestAt k i)

end Poly.Layout.Physical
