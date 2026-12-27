import Poly.UnlockNames
import Poly.UnlockSplice

/-! # Encoding the complete splice without supplying a cut or a table -/
namespace Poly.Unlock.Seam
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Layout Poly.PrismCost Poly.Block Poly.Repair Poly.Coupling.Source
open Gap.Replacement

abbrev Instance := Partition × Edge
abbrev EInst := encPair EPart encE
abbrev Frame := (List ℕ × List ℕ) × Edge × Edge
abbrev EFrame := encPair (encPair EL EL) EC
abbrev Data := (Frame × MGraph) × Trim.Pair
abbrev EData := encPair (encPair EFrame encMGraph) Trim.EP

def pos (l : List ℕ) (p : Edge) := (l.idxOf p.1,l.idxOf p.2)
def frame (p : Partition) : Frame :=
  ((away p,within p),pos (away p) p.2.1,pos (within p) p.2.2)
def lhs (p : Partition) := graph (induced p.1 (away p))
def rhs (p : Partition) : Route := (induced p.1 (within p),pos (within p) p.2.2)
def inner (r : Route) := choose (r,[trial r,duo r (edges r.1)])
def data (p : Partition) : Data := ((frame p,lhs p),inner (rhs p))
def ask (p : Instance) : Duo :=
  (addEdge (lhs p.1) (frame p.1).2.1.1 (frame p.1).2.1.2,pos (away p.1) p.2)

def cutCross (f : Frame) (k i j : ℕ) :=
  boundary f.2.1.1 f.2.1.2 f.2.2.1 f.2.2.2 k (f.1.1.idxOf i) (f.1.2.idxOf j)

def paint (f : Frame) (B C : Rows) (k : ℕ) : Rows :=
  fill (f.1.1.length + f.1.2.length) fun i j =>
    if f.1.1.contains i then
      if f.1.1.contains j then matrixEntry B (f.1.1.idxOf i) (f.1.1.idxOf j)
      else cutCross f k i j
    else
      if f.1.1.contains j then cutCross f k j i
      else matrixEntry C (f.1.2.idxOf i) (f.1.2.idxOf j)

def expand (w : Data) (z : Order.Row) :=
  paint w.1.1 (mat w.1.2 z.2.tail) (if times z = 1 then w.2.2 else w.2.1) (times z)

def crossPairs (l : List Rows) : List Trim.Pair :=
  l.flatMap fun x => l.map fun y => (x,y)

def proposals (p : Instance) := crossPairs ((Order.roll (ask p)).map (expand (data p.1)))
def branches (r : Route) := (guesses r.1).flatMap fun g => proposals ((r.1,g),r.2)
def menu (r : Route) := Unlock.solve r :: branches r
def whole (r : Route) := choose (r,menu r)

end Poly.Unlock.Seam
