import Poly.SortedTape
import Poly.MarkTarget

/-! # Global request table from the least-cost bipolar orders -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def site (H : MGraph) (d : Record) (u : List ℕ) (r v : ℕ) :=
  Mandate.instanceFor H (row (fibers d) (leader d v)) u (leader d v == r)

def batch (H : MGraph) (d : Record) (u : List ℕ) (r : ℕ) :=
  (List.range H.verts.length).map fun v => Mandate.outgoingAt (site H d u r v) v

def tickets (p : Input) (w : Solution) (r : ℕ) :=
  let H := graph p w.1
  Mandate.requests H (batch H p.2 (physicalRanks p.2 w) r)

def plainScript (j : Job) (w : Solution) : Script :=
  ((graph j.1 w.1,tickets j.1 w j.2),[])

def orderedScripts (p : Input) :=
  (pieces p.2).map fun r => plainScript (p,r) (layout (p,r))

def ordered := Outer.Direct.choices (plans orderedScripts)

variable {α : Type} {e : α ↪ List Bool} {H : α → MGraph} {d : α → Record}
    {u : α → List ℕ} {r v : α → ℕ}

@[fun_prop] theorem site_time (hH : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime d e ERecord) (hu : ComputableInPolyTime u e EL)
    (hr : ComputableInPolyTime r e encUnary) (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => site (H x) (d x) (u x) (r x) (v x)) e Mandate.EI := by
  unfold site Mandate.instanceFor Mandate.EI
  fun_prop

theorem batch_time (hH : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime d e ERecord) (hu : ComputableInPolyTime u e EL)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => batch (H x) (d x) (u x) (r x)) e ER := by
  unfold batch ER
  fun_prop

theorem plainScript_time :
    ComputableInPolyTime (fun a : Job × Solution => plainScript a.1 a.2)
      (encPair EJob ESol) encScript := by
  have hp := fst EJob ESol
  have hw := snd EJob ESol
  have hg := graph_time.comp (hp.fst'.prod hw.fst')
  have hd := hp.fst'.snd'
  have hb := batch_time hg hd (ranks_time hd hw) hp.snd'
  exact (hg.prod (Mandate.requests_time hg hb)).prod (const [])

theorem ordered_time : ComputableInPolyTime ordered EI encMasks := by
  apply choices_time
  apply plans_time
  exact mapWithInput (f:=fun p r => plainScript (p,r) (layout (p,r)))
    (pieces_time (snd _ _)) (plainScript_time.comp (id'.prod layout_time))

end Poly.Layout.Physical
