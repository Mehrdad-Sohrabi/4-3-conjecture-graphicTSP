import Poly.MarkFullRim
import Poly.UnlockDuet
import Poly.UnlockLeafBlend
import Poly.WeaveFull
import Poly.WeaveReserve
import Poly.UnlockBlendTime

/-! # Installing all pairs and triples without any terminal oracle -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Unlock.Register
abbrev Trio := ℕ × ℕ × ℕ
abbrev ETrio := encPair encUnary (encPair encUnary encUnary)

def trials (s : List ℕ) : List Trio :=
  s.flatMap fun i => s.flatMap fun j => s.map fun k => (i,j,k)

theorem trials_time : ComputableInPolyTime trials EL (encList ETrio) := by
  have s : ComputableInPolyTime id EL EL := id'
  have a := fst EL encUnary
  have b := fst (encPair EL encUnary) encUnary
  have c := fst (encPair (encPair EL encUnary) encUnary) encUnary
  refine flatMapWithInput (f:=fun t : List ℕ => fun i =>
    t.flatMap fun j => t.map fun k => (i,j,k)) s ?_
  refine flatMapWithInput (f:=fun t : List ℕ × ℕ => fun j =>
    t.1.map fun k => (t.2,j,k)) a ?_
  refine mapWithInput (f:=fun t : (List ℕ × ℕ) × ℕ => fun k => (t.1.2,t.2,k)) b.fst' ?_
  exact c.fst'.snd'.prod (c.snd'.prod (snd _ _))

def install (p : Layout.Input) (w : Solution) (i : ℕ) (t : Trio) : Station :=
  ((room p i,t),firstExit p w i,[])

abbrev Answer := Unlock.Route → Trim.Pair
def prepBy (f : Answer) (p : Layout.Input) (w : Solution) (i : ℕ) (t : Trio) : Station :=
  enrichBy f (packing p.2,install p w i t)
abbrev prep := prepBy Unlock.Seam.whole

def groupBy (f : Answer) (p : Layout.Input) (w : Solution) (i : ℕ) :=
  (trials (vertices p.2 i)).flatMap fun t => tables (prepBy f p w i t)


def rawStation (p : Layout.Input) (w : Solution) (i : ℕ) : Station :=
  ((room p i,(0,0,0)),firstExit p w i,
    groupBy Unlock.Seam.whole p w i ++ groupBy Unlock.Basic.weak p w i ++
      groupBy Unlock.Bud.solve p w i)

/-- Include the whole packing rim. Invalid tables are removed by the row check. -/
def station (p : Layout.Input) (w : Solution) (i : ℕ) : Station :=
  Mandate.withRim (packing p.2, rawStation p w i)

end Poly.Weave
