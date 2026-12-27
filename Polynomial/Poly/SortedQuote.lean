import Poly.SortedLine

/-! # Deciding which members can use the direct price -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

def quote (H : MGraph) (d : Record) (u : List ℕ) (r k : ℕ) :=
  Mandate.instanceFor H (row (fibers d) k) u (k == r)

def enough (p : Mandate.Input) (credit : ℕ) :=
  !(Mandate.poles p).isEmpty &&
    decide (Mandate.total p (Mandate.least p) + (if p.2.2 then 2 else 0)
      ≤ 2 * p.2.1.length + credit)

def setAside (H : MGraph) (d : Record) (u : List ℕ) (r : ℕ) :=
  (pieces d).filter fun k =>
    !(plain d k || enough (quote H d u r k) (allowance d k))

def declined (j : Job) (w : Solution) :=
  setAside (graph j.1 w.1) j.1.2 (physicalRanks j.1.2 w) j.2

section
variable {α : Type} {e : α ↪ List Bool} {H : α → MGraph} {D : α → Record}
    {u : α → List ℕ} {a b : α → ℕ} {p : α → Mandate.Input}

@[fun_prop] theorem quote_time (hH : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime D e ERecord) (hu : ComputableInPolyTime u e EL)
    (hr : ComputableInPolyTime a e encUnary) (hk : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => quote (H x) (D x) (u x) (a x) (b x)) e Mandate.EI := by
  unfold quote Mandate.instanceFor Mandate.EI
  fun_prop

@[fun_prop] theorem enough_time (hp : ComputableInPolyTime p e Mandate.EI)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => enough (p x) (a x)) e encBool := by
  unfold enough
  unfold Mandate.EI at hp
  fun_prop

theorem setAside_time (hH : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime D e ERecord) (hu : ComputableInPolyTime u e EL)
    (hr : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => setAside (H x) (D x) (u x) (a x)) e EL := by
  unfold setAside EL
  fun_prop

theorem declined_time :
    ComputableInPolyTime (fun a : Job × Solution => declined a.1 a.2) (encPair EJob ESol) EL := by
  have hp := fst EJob ESol
  have hw := snd EJob ESol
  have hd := hp.fst'.snd'
  exact setAside_time (graph_time.comp (hp.fst'.prod hw.fst')) hd (ranks_time hd hw) hp.snd'

end

end Poly.Layout.Physical
