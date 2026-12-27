import Poly.TrimChoose
import Gap.SourceCollapse

/-! # Enumerating two-sink orders by a bipolar rank on the contracted graph -/
namespace Poly.Layout.Mandate.Two
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open Poly.Weave
open scoped Classical

def redirect (p a i : ℕ) := if i == a then p else i

def splice (N : ℕ) (R : Rows) (s : List ℕ) (p a : ℕ) : Rows :=
  (List.range N).map fun x =>
    s.flatMap fun i => ((s.filter fun j =>
      redirect p a i == x && redirect p a j != x && (row R i).contains j).map (redirect p a))

def weight (G : MGraph) (s : List ℕ) (z : Trio) (i : ℕ) : ℕ :=
  if i == z.1 then 0 else if i == z.2.1 then 1 else
  2 + Bipolar.rank ((splice G.verts.length (adjacency G) s z.1 z.2.1,z.1,z.2.2),
    s.map (redirect z.1 z.2.1)) i

def goes (p : Mandate.Input) (z : Trio) (v i : ℕ) :=
  if p.2.1.contains i then
    decide (weight p.1.1 p.2.1 z i < weight p.1.1 p.2.1 z v)
  else decide (p.1.2.getD i 0 < p.1.2.getD v 0)

def exitsAt (p : Mandate.Input) (z : Trio) (v : ℕ) :=
  (Outer.indices p.1.1).filter fun e =>
    touches p.1.1 v e && goes p z v (away p.1.1 v e)

def amount (p : Mandate.Input) (z : Trio) (v : ℕ) :=
  let u := exitsAt p z v
  u.length + if u.isEmpty || !(choose p.1.1 v u).isEmpty then 0 else 1

def total (p : Mandate.Input) (z : Trio) := (p.2.1.map (amount p z)).sum

def usable (p : Mandate.Input) (z : Trio) :=
  p.2.1.all fun i => !(exitsAt p z i).isEmpty &&
    p.2.1.all fun j => (i == j || weight p.1.1 p.2.1 z i != weight p.1.1 p.2.1 z j)

def offers (p : Mandate.Input) (c : ℕ) :=
  (trials p.2.1).filter fun z => usable p z && decide (total p z ≤ 2 * p.2.1.length + c)

def picked (p : Mandate.Input) (c : ℕ) : Trio := (offers p c).headD (0,0,0)

def choices (p : Mandate.Input) (c : ℕ) : Rows :=
  (List.range p.1.1.verts.length).map (exitsAt p (picked p c))

end Poly.Layout.Mandate.Two
