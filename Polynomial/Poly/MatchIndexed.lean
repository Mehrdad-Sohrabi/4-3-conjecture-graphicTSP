import Poly.MatchIntLP
import Poly.MatchIndex

/-! # Indexed optimization calls for the matching routine -/
namespace Poly.Matching.Linear
open Poly.Face
variable {I J : Type} [Fintype J] [DecidableEq J]

abbrev IntegerSolver := {I J : Type} → {m n : ℕ} → (Fin m ≃ I) → (Fin n ≃ J) →
  MatrixLP I J → (J → ℤ) → J → ℚ

def Solves (s : IntegerSolver) :=
  ∀ {I J : Type} [Fintype J] {m n : ℕ} (r : Fin m ≃ I) (e : Fin n ≃ J)
    (A : MatrixLP I J) (c : J → ℤ), (∃ u, Minimizes A c u) →
      Minimizes A c (rvec (s r e A c))

def program (s : IntegerSolver) (i : Index I) (j : Index J) : Solver I J :=
  fun L => s (i.either (j.pair Index.bit)).atIndex j.atIndex (integerMatrix L) (objective L)

theorem program_exact {s : IntegerSolver} (h : Solves s) (i : Index I) (j : Index J) :
    Exact (program s i j) := by
  intro L hl
  have hs := h (i.either (j.pair Index.bit)).atIndex j.atIndex
    (integerMatrix L) (objective L) (optimum L hl)
  exact ⟨(integerMatrix_ok L _).mp hs.1,
    fun y hy => objective_ok L _ y (hs.2 _ ((integerMatrix_ok L y).mpr hy))⟩

end Poly.Matching.Linear

namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching
variable {G : MGraph} (hG : G.WF) (hd : 1 ≤ G.edges.length)

def runWith (s : Linear.IntegerSolver) (hG : G.WF) (hd : 1 ≤ G.edges.length)
    (x : Point G.Edge) :=
  algorithm hG hd (Linear.program s (rowIndex hG) (colIndex hG)) x (denom x)

theorem runWith_ok {s : Linear.IntegerSolver} (hs : Linear.Solves s)
    {x : Point G.Edge} (hx : Feasible (H hG) x) :
    Decomposes (H hG) x (denom x) (G.edges.length+1) (runWith s hG hd x) :=
  algorithm_ok hG hd _ (Linear.program_exact hs _ _) hx (denom_ok x)

theorem runWith_LP {s : Linear.IntegerSolver} (hs : Linear.Solves s)
    {x : Point G.Edge} (hx : Feasible (H hG) x) :
    (runWith s hG hd x).separated * (Cuts.pairs (vertices G)).length ≤
      ((G.edges.length+1)*(2*G.edges.length+1)) * (G.verts.length*G.verts.length) :=
  LP_calls hG hd _ (Linear.program_exact hs _ _) hx (denom_ok x)

end Poly.Matching.Graph
