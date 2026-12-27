import Poly.RelaySchedule
import Poly.RemoteFixMask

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

def distributeLaw (j : Job) (w : Solution) (T : Rows) :=
  let s := targets j w
  let Q := rowsOn j w s T
  (Outer.joint (graphOn j w s,Q)).map (mask j w s Q)

abbrev EDistribution := Coupling.Machine.encLaw Program.EB

variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution} {R : α → Rows}

theorem distribution_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (ht : ComputableInPolyTime R e ER) :
    ComputableInPolyTime (fun u => distributeLaw (J u) (W u) (R u)) e EDistribution := by
  have hs := targets_time.comp (hj.prod hw)
  have hq := rowsOn_time hj hw hs ht
  have hp := Outer.joint_time.comp ((graphOn_time hj hw hs).prod hq)
  have hi := fst e Program.EB
  exact Coupling.Machine.map_time (f:=fun u => mask (J u) (W u)
    (targets (J u) (W u)) (rowsOn (J u) (W u) (targets (J u) (W u)) (R u))) hp
      (mask_time (hj.comp hi) (hw.comp hi) (hs.comp hi) (hq.comp hi) (snd _ _))

def pick (j : Job) (w : Solution) (v : ℕ) (l : Coupling.Law (List Bool)) :=
  ((terminals j w ++ Loans.choices (((j.1,v),w),l) j.2).filter fun i => !(targets j w).contains i)

def flipList (j : Job) (w : Solution) := (switches j w ++ arms j w) ++ targets j w

theorem flip_time : ComputableInPolyTime (fun a : Job × Solution => flipList a.1 a.2)
    EWJob EL := listAppend' (listAppend' switches_time arms_time) targets_time

end Poly.Layout.Physical.Remote
