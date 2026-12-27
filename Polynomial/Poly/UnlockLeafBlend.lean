import Poly.UnlockRemove

/-! # The shared-terminal algorithm guesses only labels of physical edges -/
namespace Poly.Unlock.Bud
open GraphicTSP Poly.Block Poly.Trim Poly.Unlock.Seam Poly.Repair Poly.Coupling.Source
open Gap.Replacement

def beyond (p : Partition) := p.2.2.1 :: away p
def physical (p : Partition) := graph (induced p.1 (beyond p))
def frame (p : Partition) : Seam.Frame :=
  ((beyond p,within p),(p.2.2.1,p.2.1.2),p.2.2.2,p.1.length)
def data (p : Partition) : Seam.Data := ((frame p,physical p),inner (rhs p))
def ask (p : Instance) : Duo :=
  let h := pos (beyond p.1) (p.1.2.2.1,p.1.2.1.2)
  (addEdge (physical p.1) h.1 h.2,pos (beyond p.1) p.2)

def slip (l : List ℕ) (B : Rows) (i j : ℕ) :=
  if l.contains i && l.contains j then matrixEntry B (l.idxOf i) (l.idxOf j) else 0

def paint (f : Seam.Frame) (B C : Rows) (k : ℕ) : Rows :=
  fill f.2.2.2 (link (fun i j => slip f.1.1 B i j + slip f.1.2 C i j) f.2.1.2 f.2.2.1 k)

def expand (w : Seam.Data) (z : Order.Row) :=
  paint w.1.1 (mat w.1.2 z.2.tail) (if times z = 1 then w.2.2 else w.2.1) (times z)

def proposals (p : Instance) := crossPairs ((Order.roll (ask p)).map (Bud.expand (Bud.data p.1)))
def branches (r : Route) := (guesses r.1).flatMap fun g => Bud.proposals ((r.1,g),r.2)
def solve (r : Route) := choose (r,whole r :: (Bud.branches r ++ Remove.both r))

end Poly.Unlock.Bud
