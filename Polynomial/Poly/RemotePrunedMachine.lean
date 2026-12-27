import Poly.RelayMachine
import Poly.PruneJointSpec

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Weave.Hybrid Poly.Coupling.Stack Poly.Coupling.Stack.Bits

def prunedLaw (j : Job) (w : Solution) (s D : List ℕ) (T : Rows) :=
  let Q := rowsOn j w s T
  (Outer.Pruned.run ((graphOn j w s,Q),D)).map (mask j w s Q)


variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution} {R : α → Rows}

theorem prunedLaw_time {U D : α → List ℕ} (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hs : ComputableInPolyTime U e EL)
    (hd : ComputableInPolyTime D e EL) (ht : ComputableInPolyTime R e ER) :
    ComputableInPolyTime (fun u => prunedLaw (J u) (W u) (U u) (D u) (R u)) e EDistribution := by
  have hq := rowsOn_time hj hw hs ht
  have hp := Outer.Pruned.run_time.comp (((graphOn_time hj hw hs).prod hq).prod hd)
  have hi := fst e Program.EB
  exact Coupling.Machine.map_time (f:=fun u => mask (J u) (W u)
    (U u) (rowsOn (J u) (W u) (U u) (R u))) hp
      (mask_time (hj.comp hi) (hw.comp hi) (hs.comp hi) (hq.comp hi) (snd _ _))

end Poly.Layout.Physical.Remote
