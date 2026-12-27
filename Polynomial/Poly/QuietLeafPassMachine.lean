import Poly.RedRunLeafPass
import Poly.SheetCheckLeaf

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
open Poly.Weave Mandate.Staged
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {P : Fin n → Finset X.Wire} {A B : X.Wire → Fin n} {s : Sheet} {z : Quadruple}
    {Z : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire}

def leafEnd (H : MGraph) (U : List ℕ) (i : ℕ) :=
  let p := H.endsN i
  if U.contains p.1 then p.1 else p.2

def leafRoute (p : Mandate.Input) (z : Quadruple) (L : List ℕ) (y : ℕ) :=
  p.1.1.verts.all fun v => !(L.contains v) || (Mandate.Staged.exitsAt p z v).all fun e =>
    (!(L.contains (Mandate.away p.1.1 v e))) == (v == y)

def leafConditions (p : Mandate.Input) (z : Quadruple) (T : Rows) (s : Sheet) (x y : ℕ) :=
  (!(Mandate.Staged.exitsAt p z x).contains s.1.2.1 && (Mandate.Staged.exitsAt p z y).contains s.1.2.2) &&
    leafRoute p z s.1.1 y && (Mandate.Staged.exitsAt p z y).all (row T y).contains

def checkedLeafPass (j : Job) (w : Solution) (k : ℕ) (z : Quadruple) (s : Sheet) :=
  let H := graph j.1 w.1
  checkedLeaf j w k [] s && leafConditions (leafInput j w k) z (leafTickets j w k z) s
    (leafEnd H s.1.1 s.1.2.1) (leafEnd H s.1.1 s.1.2.2)

section
variable {α : Type} {e : α ↪ List Bool} {u : α → Sheet} {a b : α → ℕ} {T : α → Rows}
    {j : α → Job} {p : α → Mandate.Input} {W : α → Solution} {t : α → Quadruple}

@[fun_prop] theorem leafEnd_time {H : α → MGraph} {L : α → List ℕ}
    (hh : ComputableInPolyTime H e encMGraph) (hl : ComputableInPolyTime L e EL)
    (hi : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => leafEnd (H x) (L x) (a x)) e encUnary := by
  unfold leafEnd
  fun_prop

@[fun_prop] theorem leafRoute_time {L : α → List ℕ}
    (hp : ComputableInPolyTime p e Mandate.EI) (hz : ComputableInPolyTime t e EQuadruple)
    (hl : ComputableInPolyTime L e EL) (hy : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => leafRoute (p x) (t x) (L x) (b x)) e encBool := by
  unfold leafRoute
  fun_prop

@[fun_prop] theorem leafConditions_time
    (hp : ComputableInPolyTime p e Mandate.EI) (hz : ComputableInPolyTime t e EQuadruple)
    (ht : ComputableInPolyTime T e ER) (hs : ComputableInPolyTime u e ESheet)
    (hx : ComputableInPolyTime a e encUnary) (hy : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => leafConditions (p x) (t x) (T x) (u x) (a x) (b x)) e encBool := by
  unfold leafConditions
  fun_prop

@[fun_prop] theorem checkedLeafPass_time (hj : ComputableInPolyTime j e EJob)
    (hw : ComputableInPolyTime W e ESol) (hk : ComputableInPolyTime a e encUnary)
    (hz : ComputableInPolyTime t e EQuadruple) (hs : ComputableInPolyTime u e ESheet) :
    ComputableInPolyTime (fun x => checkedLeafPass (j x) (W x) (a x) (t x) (u x)) e encBool := by
  have hh := graph_time.comp (hj.fst'.prod hw.fst')
  exact bool_and' (checkedLeaf_time hj hw hk (const []) hs)
    (leafConditions_time (leafInput_time hj hw hk) hz (leafTickets_time hj hw hk hz) hs
      (leafEnd_time hh hs.fst'.fst' hs.fst'.snd'.fst')
      (leafEnd_time hh hs.fst'.fst' hs.fst'.snd'.snd'))

end
end Poly.Layout.Physical.Remote
