import GraphicTSP.Found.Graph.Bfs
import GraphicTSP.Found.PolyTime.Basic
import Poly.Splits
import Mathlib.Tactic

/-! # Computing a labelled two- or three-edge split

Children always store the virtual edge(s) first. A three-edge contraction
uses the name of a vertex from the deleted shore. This keeps every label
in the original range and prevents naming collisions within a piece.
-/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
abbrev Ids := List ℕ
abbrev Wire := (Ids × Ids) × Ids
abbrev E := encList encUnary
abbrev U := encPair (encPair E E) E

def ids (G : MGraph) := List.range G.edges.length

def after (G : MGraph) (B : Ids) := (ids G).map fun i => !(B.contains i)

def tests (G : MGraph) := (ids G).flatMap fun i =>
  (ids G).flatMap fun j => (ids G).map fun k => [i,j,k]

def shores (G : MGraph) := (tests G).flatMap fun B =>
  G.verts.map fun v => G.reachSel (after G B) [v]

def side (G : MGraph) (S : Ids) (b : Bool) :=
  G.verts.filter fun v => S.contains v == b

def cross (G : MGraph) (S : Ids) (i : ℕ) :=
  S.contains (G.endsN i).1 != S.contains (G.endsN i).2

def cuts (G : MGraph) (S : Ids) := (ids G).filter (cross G S)

def good (G : MGraph) (S : Ids) (k : ℕ) :=
  decide ((cuts G S).length = k ∧ k ≤ (side G S true).length ∧ k ≤ (side G S false).length)

def candidates (G : MGraph) (k : ℕ) := (shores G).filter fun S => good G S k

def options (G : MGraph) := candidates G 2 ++ candidates G 3

def pick (G : MGraph) := (options G).headD []

def localIds (G : MGraph) (S : Ids) (b : Bool) :=
  (ids G).filter fun i => (S.contains (G.endsN i).1 == b) && (S.contains (G.endsN i).2 == b)

def pin (G : MGraph) (S : Ids) (b : Bool) (i : ℕ) :=
  if S.contains (G.endsN i).1 == b then (G.endsN i).1 else (G.endsN i).2

def pair (G : MGraph) (S : Ids) := (cuts G S).length == 2

def hub (G : MGraph) (S : Ids) (b : Bool) := (side G S (!b)).headD 0

def virtuals (G : MGraph) (S : Ids) (b : Bool) : List (ℕ × ℕ) :=
  let B := cuts G S
  let f := pin G S b
  if pair G S then [(f (B.headD 0),f (B.tail.headD 0))]
  else B.map fun i => (f i,hub G S b)

def child (G : MGraph) (S : Ids) (b : Bool) : MGraph :=
  ⟨(side G S b) ++ (if pair G S then [] else [hub G S b]),
   virtuals G S b ++ (localIds G S b).map G.endsN⟩

def front (G : MGraph) (S : Ids) := if pair G S then 1 else (cuts G S).length

def source (G : MGraph) (S : Ids) (i : ℕ) :=
  if cross G S i then (if pair G S then 0 else (cuts G S).idxOf i)
  else if S.contains (G.endsN i).1 then front G S + (localIds G S true).idxOf i
  else (child G S true).edges.length + (front G S + (localIds G S false).idxOf i)

def wire (G : MGraph) (S : Ids) : Wire :=
  (((ids G).map (source G S),List.range (front G S)),List.range (front G S))

end Poly.Cut
