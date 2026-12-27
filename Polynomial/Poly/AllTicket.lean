import Poly.AllOptions
import Poly.TrimAssign

namespace Poly.Layout.Physical.Remote.All
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P Q : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)} {h : Recorded d C} {hw : Written d C X w}
    {l : Coupling.Law (List Bool)}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

abbrev Selected (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) :=
  name d C k ∈ pruneEligible (job d C r) w

noncomputable abbrev allDrops (d : Record) (C : Cover G) (w : Solution) (r : C.Piece) :=
  (pruneEligible (job d C r) w).flatMap (All.selection (job d C r) w)

noncomputable def pickList (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) :=
  All.selection (job d C r) w (name d C k)

def LocalTicket (h : Recorded d C) (hw : Written d C X w) (Q : Fin n → Finset X.Wire)
    (r k : C.Piece) :=
  ∃ P, Outer.Requests (encoding h hw) (All.tickets (job d C r) w (name d C k)) P ∧
    ∀ i ∈ fiber k, Q i = P i

def Clean (h : Recorded d C) (hw : Written d C X w) (P : Fin n → Finset X.Wire)
    (r k : C.Piece) :=
  let D := All.pickList d C w r k
  let Q := Outer.Pruned.restrict (encoding h hw) D P
  let a := fun e : Kept h hw D => X.a e.val
  let b := fun e : Kept h hw D => X.b e.val
  (∀ i ∈ fiber k, ∀ e ∈ P i, ((encoding h hw).idx e).val ∉ D) ∧
    ∀ i ∈ fiber k, (Q i).Nonempty →
      (Q i).card = 2 ∧ Q i ⊆ Labelled.inc a b i ∧ Safe a b i (fun e => decide (e ∈ Q i))

end Poly.Layout.Physical.Remote.All
