import Poly.RelayBlock
import Poly.RelayRunTime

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

open Poly.Block Poly.Block.Matrix Poly.Residual

def solveWith (f : Desk → Station) :=
  tour (Matrix.select (both 0 (tests f redRows)))

def Rings (f : Desk → Station) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ∀ C : Cover G, ∀ d, Recorded d C → ∃ r, RingBudget f C d r

theorem solution (ht : ComputableInPolyTime f EDesk Weave.ES) (hf : Fits f)
    (hs : Rings f) : Poly.Solves (solveWith f) := by
  apply Residual.reduction (tests_time ht redRows_time)
  intro n G hg hn _ C d hd
  obtain ⟨r,hr⟩ := hs hg hn C d hd
  exact block_bound hd hg (by simp; omega) hf hr

end Poly.Layout.Physical.Remote
