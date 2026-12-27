import Poly.BipolarResult
import Poly.LayoutAdjacency

/-! # Greedily extend a seed at either end in the computed order.
The state is a filtered copy of the edge table on every pass.
-/
namespace Poly.Pathway
open Poly.Layout GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
abbrev Input := Bipolar.Task × Table
abbrev EPath := encPair Bipolar.ED ET
abbrev EK := encPair EP EP

def touches (l : Table) (i : ℕ) := l.any fun z => z.2.1 == i || z.2.2 == i

def across (p : Bipolar.Task) (l : Table) (i j : ℕ) :=
  touches l i &&
    ((decide (Bipolar.rank p i < Bipolar.rank p j) &&
      l.all fun z => decide (Bipolar.rank p z.2.1 ≤ Bipolar.rank p i) &&
        decide (Bipolar.rank p z.2.2 ≤ Bipolar.rank p i)) ||
    (decide (Bipolar.rank p j < Bipolar.rank p i) &&
      l.all fun z => decide (Bipolar.rank p i ≤ Bipolar.rank p z.2.1) &&
        decide (Bipolar.rank p i ≤ Bipolar.rank p z.2.2)))

def cand (p : Input) (l : Table) :=
  p.2.filter fun z => across p.1 l z.2.1 z.2.2 || across p.1 l z.2.2 z.2.1

def advance (p : Input) (l : Table) (_ : Link) :=
  let r := cand p l
  p.2.filter fun z => l.contains z || (!r.isEmpty && (r.headD z == z))

def start (p : Input) (s : Table) := p.2.filter s.contains
def extend (p : Input) (s : Table) := p.2.foldl (advance p) (start p s)

end Poly.Pathway
