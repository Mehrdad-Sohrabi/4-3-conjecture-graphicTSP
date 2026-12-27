import Poly.MatchIndexed
import Poly.LPEllipsoid

/-! # Deterministic short lists on labelled multigraphs

This instantiates every oracle. The input graph comes with its edge
order and its well-formedness proof. The point has rational entries.
-/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching

def integerSolve : Linear.IntegerSolver := fun r e A c => Poly.Face.solveIndexed r e A c

theorem solves : Linear.Solves integerSolve := by
  intro I J fj m n r e A c h
  exact Poly.Face.solveIndexed_spec r e A c h

variable {G : MGraph} (hG : G.WF) (hd : 1 ≤ G.edges.length) {x : Point G.Edge}

def run (hG : G.WF) (hd : 1 ≤ G.edges.length) (x : Point G.Edge) :=
  runWith integerSolve hG hd x

theorem run_spec (hx : Feasible (H hG) x) :
    Decomposes (H hG) x (denom x) (G.edges.length+1) (run hG hd x) :=
  runWith_ok hG hd solves hx

theorem run_LP (hx : Feasible (H hG) x) :
    (run hG hd x).separated * (Cuts.pairs (vertices G)).length ≤
      ((G.edges.length+1)*(2*G.edges.length+1)) * (G.verts.length*G.verts.length) :=
  runWith_LP hG hd solves hx

theorem lemma_2_1 (hx : Feasible (H hG) x) (hp : x.mass = 1) :
    let z := run hG hd x
    Coupling.Valid z.out ∧
    (∀ p ∈ z.out.cells, IsPerfectMatching G (· ∈ p.value)) ∧
    (∀ e, (Coupling.score (used e) z.out.cells : ℚ) = z.out.den * x.r e) ∧
    z.out.cells.length ≤ G.edges.length+1 ∧
    z.out.den.size ≤ (denom x).size + G.edges.length.size * (G.edges.length+1) ∧
    z.weighted ≤ (G.edges.length+1) * (G.edges.length+1) ∧
    z.separated ≤ (G.edges.length+1) * (2*G.edges.length+1) :=
  short_list hG hd _ (Linear.program_exact solves (rowIndex hG) (colIndex hG)) hx hp

end Poly.Matching.Graph
