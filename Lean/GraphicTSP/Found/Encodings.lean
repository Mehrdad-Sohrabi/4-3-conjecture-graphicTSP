module

public import GraphicTSP.Found.Graph.Defs
-- Modified from BSS Encodings.lean. Omit machine encodings.
@[expose] public section
namespace GraphicTSP
/-! ### Edge sets, joins and multiplicities read from lists -/

namespace MGraph

variable (G : MGraph)

/-- The list `l` (aligned with `G.edges`) read as an edge set. -/
def edgeSet (l : List Bool) : G.Edge → Prop := fun e ↦ l.getD e.val false = true

open Classical in
/-- The edge set `Q` has odd degree at every vertex: a `V(G)`-join. -/
def IsVJoin (Q : G.Edge → Prop) : Prop :=
  ∀ v ∈ G.verts, Odd (Finset.univ.filter fun e ↦ Q e ∧ G.Incident e v).card

open Classical in
/-- The weight of the edge set `Q` under the weights `w` (aligned with `G.edges`). -/
noncomputable def weight (w : List ℕ) (Q : G.Edge → Prop) : ℕ :=
  ∑ e ∈ Finset.univ.filter Q, w.getD e.val 0

/-- The list `m` (aligned with `G.edges`) read as a multiplicity vector. -/
def multOf (m : List ℕ) : G.Edge → ℕ := fun e ↦ m.getD e.val 0

end MGraph

end GraphicTSP
