import Poly.MatchAlgorithm
import Poly.LPIndex
import Mathlib.Data.List.NodupEquivFin

/-! # Explicit orderings for the min-cut LP -/
namespace Poly.Matching.Graph
open GraphicTSP Poly.Face
variable {G : MGraph}

def vertexIndex (hG : G.WF) : Index (Vertex G) :=
  ⟨G.verts.length,(List.Nodup.getEquiv G.verts hG.nodup).trans
    (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))⟩

def labelIndex (hG : G.WF) : Index (Labels G) :=
  (Index.fin G.edges.length).either (vertexIndex hG)

def rowIndex (hG : G.WF) : Index (Linear.Rows (Labels G)) :=
  Index.bit.either ((labelIndex hG).pair Index.bit)

def colIndex (hG : G.WF) : Index (Linear.Cols (Vertex G) (Labels G)) :=
  (vertexIndex hG).either (labelIndex hG)

theorem row_size (hG : G.WF) :
    (rowIndex hG).size = 2 + (G.edges.length + G.verts.length) * 2 := rfl

theorem col_size (hG : G.WF) :
    (colIndex hG).size = G.verts.length + (G.edges.length + G.verts.length) := rfl

theorem pairs_bound (G : MGraph) :
    (Cuts.pairs (vertices G)).length ≤ G.verts.length ^ 2 := by
  simpa only [vertices_size,pow_two] using Cuts.pairs_length (vertices G)

end Poly.Matching.Graph
