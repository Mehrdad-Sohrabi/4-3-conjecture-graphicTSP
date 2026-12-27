import Poly.MatchRebuild
import Poly.LPEnumerate

/-! # Building all pair-cut templates directly from labelled graph lists -/
namespace Poly.Matching.Compiler
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity Poly.Face Poly.Face.Raw Batch

abbrev Key := Bool × Bool × ℕ
abbrev keyCode := encPair encBool (encPair encBool encUnary)

def virt (u : ℕ) : Key := (false,false,u)
def tags (G : MGraph) : List Key :=
  ((List.range G.edges.length).map fun e => (true,false,e)) ++
    (G.verts.map fun v => (true,true,v))
def names (G : MGraph) := G.verts.map virt ++ tags G

def ind (i j : Key) : ℤ := if i = j then 1 else 0

def singleRow (W : List Key) (i : Key) (z b : ℤ) : LinearInequality :=
  ⟨W.map (fun j => if i = j then z else 0),b⟩

def terminal (W : List Key) (s t : ℕ) (b : Bool) :=
  if b then singleRow W (virt t) 1 0 else singleRow W (virt s) (-1) (-1)

def box (W : List Key) (i : Key) (b : Bool) :=
  if b then singleRow W i 1 1 else singleRow W i (-1) 0

def link (G : MGraph) (r : ℕ) (e : Key) :=
  if e.2.1 then (e.2.2,r) else G.endsN e.2.2

def directed (W : List Key) (u v : ℕ) (e : Key) : LinearInequality :=
  ⟨W.map (fun j => ind (virt u) j - ind (virt v) j - ind e j),0⟩

def band (G : MGraph) (r : ℕ) (e : Key) (b : Bool) :=
  let p := link G r e
  if b then directed (names G) p.2 p.1 e
  else directed (names G) p.1 p.2 e

def both {α : Type} (f : Bool → α) := [f (finTwoEquiv 0),f (finTwoEquiv 1)]

def system (G : MGraph) (r s t : ℕ) :=
  (G.verts.length + (G.edges.length + G.verts.length),
    (both (terminal (names G) s t) ++
      (tags G).flatMap (fun e => both (band G r e))) ++
      (names G).flatMap (fun i => both (box (names G) i)))

def apart (V : List ℕ) : List (ℕ × ℕ) :=
  (V.flatMap fun i => V.map fun j => (i,j)).filter fun p => decide (p.1 ≠ p.2)

def byName (G : MGraph) (r : ℕ) : Frame :=
  let idOf := fun u => G.verts.idxOf u
  (((G.verts.map idOf,idOf r),(apart G.verts).map fun p => system G r p.1 p.2),
   G.verts.map (fun u => decide (u = r)),
   (List.range G.edges.length).map (fun i => (idOf (G.endsN i).1,idOf (G.endsN i).2)),
   (names G).map fun k => if k.1 then (if k.2.1 then (false,1) else (true,k.2.2))
     else (false,0))

def compile (G : MGraph) := byName G (G.endsN 0).1

end Poly.Matching.Compiler
