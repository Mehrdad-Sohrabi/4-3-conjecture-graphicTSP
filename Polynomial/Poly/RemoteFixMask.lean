import Poly.RemoteFixLine
import Poly.RemoteFixPulse

/-! # A restored mask in physical index order -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel Gap.Labelled Gap.Circle.Stem
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}
    {Q : Rows} {l : X.Pivot k}


def fill (H : MGraph) (d : Record) (R : Rows) (S : List ℕ) (Q : Rows)
    (x : List Bool) (t i : ℕ) :=
  if S.contains t then pulse d R Q t x (side H d t (port d R t) (otherPort d R t) i)
  else x.getD i false

def corrected (H : MGraph) (d : Record) (R : Rows) (S : List ℕ) (Q : Rows)
    (x : List Bool) (i : ℕ) :=
  let t := leader d (H.endsN i).1
  if t == leader d (H.endsN i).2 then fill H d R S Q x t i else x.getD i false

def mask (j : Job) (w : Solution) (S : List ℕ) (Q : Rows) (x : List Bool) :=
  let H := graph j.1 w.1
  (Outer.indices H).map (corrected H j.1.2 (dropTable j w) S Q x)

section
variable {α : Type} {e : α ↪ List Bool}
    {D : α → Record} {R Q : α → Rows} {S : α → List ℕ} {t i : α → ℕ} {H : α → MGraph}
    {x : α → List Bool} {J : α → Job} {W : α → Solution}

@[fun_prop] theorem fill_time (hh : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime D e ERecord) (hr : ComputableInPolyTime R e ER)
    (hs : ComputableInPolyTime S e EL) (hq : ComputableInPolyTime Q e ER)
    (hx : ComputableInPolyTime x e Program.EB)
    (ht : ComputableInPolyTime t e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => fill (H z) (D z) (R z) (S z) (Q z) (x z) (t z) (i z))
      e encBool := by
  unfold fill
  fun_prop

@[fun_prop] theorem corrected_time (hh : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime D e ERecord) (hr : ComputableInPolyTime R e ER)
    (hs : ComputableInPolyTime S e EL) (hq : ComputableInPolyTime Q e ER)
    (hx : ComputableInPolyTime x e Program.EB) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => corrected (H z) (D z) (R z) (S z) (Q z) (x z) (i z))
      e encBool := by
  unfold corrected
  fun_prop

@[fun_prop] theorem mask_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hs : ComputableInPolyTime S e EL)
    (hq : ComputableInPolyTime Q e ER) (hx : ComputableInPolyTime x e Program.EB) :
    ComputableInPolyTime (fun z => mask (J z) (W z) (S z) (Q z) (x z)) e Program.EB := by
  have hh := graph_time.comp (hj.fst'.prod hw.fst')
  have hd := hj.fst'.snd'
  have hr := drop_time hj hw
  have hi := fst e encUnary
  exact mapWithInput (Outer.indices_time.comp hh) (corrected_time (hh.comp hi)
    (hd.comp hi) (hr.comp hi) (hs.comp hi) (hq.comp hi) (hx.comp hi) (snd _ _))

end

theorem mask_length (j : Job) (w : Solution) (S : List ℕ) (Q : Rows) (x : List Bool) :
    (mask j w S Q x).length = (graph j.1 w.1).edges.length := by
  simp [mask,Outer.indices]

end Poly.Layout.Physical.Remote
