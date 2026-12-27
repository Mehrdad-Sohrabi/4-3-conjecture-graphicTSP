import Poly.SortedChange
import Gap.PivotBatch

/-! # Changing the physical sources of a given list of two-exit members

The input edge order is kept even when two modified edges are parallel.
At a chosen member we move both exits to the first vertex with a drop in
its list. The second endpoint asks for its internal incidences exactly when
the recomputed safety test on the modified graph allows it. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def sites (d : Record) (R : Rows) (k : ℕ) :=
  (row (fibers d) k).filter fun v => !(row R v).isEmpty

def port (d : Record) (R : Rows) (k : ℕ) :=
  (sites d R k).headD 0

def otherPort (d : Record) (R : Rows) (k : ℕ) :=
  ((sites d R k).filter fun i => i != port d R k).headD 0

def slot (R : Rows) (x : ℕ) := (row R x).headD 0

def move (d : Record) (R : Rows) (S : List ℕ) (i x : ℕ) :=
  if S.contains (leader d x) && (row R x).contains i then port d R (leader d x) else x

def redirect (d : Record) (R : Rows) (S : List ℕ) (H : MGraph) : MGraph where
  verts := H.verts
  edges := (Outer.indices H).map fun i =>
    (move d R S i (H.endsN i).1,move d R S i (H.endsN i).2)

def replace (d : Record) (R : Rows) (S : List ℕ) (H K : MGraph) (T : Rows) :=
  (List.range H.verts.length).map fun v =>
    if S.contains (leader d v) then
      if v == port d R (leader d v) then
        [slot R v,slot R (otherPort d R (leader d v))]
      else if v == otherPort d R (leader d v) then
        let t := stays H d v
        if Mandate.safe K v t then t else []
      else []
    else row T v

def graphOn (j : Job) (w : Solution) (S : List ℕ) :=
  redirect j.1.2 (dropTable j w) S (graph j.1 w.1)

def rowsOn (j : Job) (w : Solution) (S : List ℕ) (T : Rows) :=
  replace j.1.2 (dropTable j w) S (graph j.1 w.1) (graphOn j w S) T

end Poly.Layout.Physical.Remote
