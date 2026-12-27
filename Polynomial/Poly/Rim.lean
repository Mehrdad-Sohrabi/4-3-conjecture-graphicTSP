import GraphicTSP.Found.Graph.Bfs
import Poly.PruneTime

/-! # Local rerouting by growing the excluded component
A trial just checks whether the endpoints of the designated edge are
still connected after a vertex is removed. Recompute the path by BFS.
The output is the complement of the final excluded set.
-/
namespace Poly.Rim
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime
abbrev Input := (MGraph × ℕ) × List ℕ
abbrev encIn := encPair (encPair encMGraph encUnary) (encList encUnary)

def permitted (G : MGraph) (a : ℕ) (d : List ℕ) :=
  (List.range G.edges.length).map fun i =>
    i != a && !d.contains (G.endsN i).1 && !d.contains (G.endsN i).2

def route (G : MGraph) (a : ℕ) (d : List ℕ) :=
  !d.contains (G.endsN a).1 && !d.contains (G.endsN a).2 &&
    (G.reachSel (permitted G a d) [(G.endsN a).1]).contains (G.endsN a).2

def touch (G : MGraph) (d : List ℕ) (u : ℕ) :=
  !d.contains u && G.edges.any fun e =>
    (e.1 == u && d.contains e.2) || (e.2 == u && d.contains e.1)

def candidates (G : MGraph) (a : ℕ) (d : List ℕ) :=
  G.verts.filter fun u => touch G d u && route G a (u::d)

def step (x : MGraph × ℕ) (d : List ℕ) :=
  let cs := candidates x.1 x.2 d
  if cs.isEmpty then d else
    x.1.verts.filter fun u => (u == cs.headD 0) || d.contains u

def grow (p : Input) :=
  (step p.1)^[p.1.1.verts.length] (p.1.1.verts.filter fun i => p.2.contains i)

def rim (p : Input) := p.1.1.verts.filter fun i => !(grow p).contains i
end Poly.Rim
