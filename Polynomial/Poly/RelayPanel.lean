import Poly.RelayReady
import Poly.WideBounds
import Poly.WideTime
import Poly.ArcHostStation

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

def task (g : Job × Solution → Rows) (j : Job) : Wide.Task :=
  let a := named j
  let w := layout a
  let l := distributeLaw a w (g (a,w))
  ((((j,w),l),flipList a w),pick a w j.2 l)

def panel (f : Desk → Station) (a : Desk) := ArcHost.augment a.1.1 a.2 (f a)

def pass (f : Desk → Station) (g : Job × Solution → Rows) (j : Job) :=
  let t := task g j
  Wide.run (panel f) t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2

def tests (f : Desk → Station) (g : Job × Solution → Rows) (p : Layout.Input) :=
  (List.range (order p.2)).flatMap fun i => pass f g (p,i)


end Poly.Layout.Physical.Remote
