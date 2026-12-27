import Poly.ScopeDirect
import Poly.PruneJointResult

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
open Gap.Assembly
variable {h : Recorded d C} {hw : Written d C X w} {U D : List ℕ} {z : ℝ}
abbrev Kept (h : Recorded d C) (hw : Written d C X w) (D : List ℕ) :=
    Outer.Pruned.Live (encoding h hw) D


def canTrim (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) : Bool :=
  enough (quote (Outer.Pruned.shrink (graph j.1 w.1) D) j.1.2 (physicalRanks j.1.2 w)
    j.2 i) (allowance j.1.2 i)

def localTickets (j : Job) (w : Solution) (D : List ℕ) : Rows :=
  let H := graph j.1 w.1
  let K := Outer.Pruned.shrink H D
  let R := Mandate.requests K (batch K j.1.2 (physicalRanks j.1.2 w) j.2)
  R.map fun t => t.map fun i => (Outer.Pruned.keep H D).getD i 0

noncomputable def liveTape (h : Recorded d C) (hw : Written d C X w) (D : List ℕ) :
    Mandate.Tape (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
      (Outer.Pruned.shrink (graph (graphInput G,d) w.1) D) where
  idx := (Outer.Pruned.encoding (encoding h hw) D).idx
  verts := (tape h hw).verts
  ends := by
    intro e
    rw [(Outer.Pruned.encoding (encoding h hw) D).ends]
    rcases sides X e.val with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
    · exact .inl rfl
    exact .inr rfl
  ne := fun e => (X.physical e.val).ne

theorem liveFits (h : Recorded d C) (hw : Written d C X w) (ho : Downward X) (k : C.Piece)
    (D : List ℕ) :
    Mandate.Fits (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
      (fiber k) X.level (row (fibers d) (name d C k)) (physicalRanks d w) := by
  have hf := Physical.fits h hw ho k
  exact ⟨hf.names,hf.unique,fun e => hf.down e.val,fun e => hf.weak e.val,hf.levels⟩


end Poly.Layout.Physical.Remote
