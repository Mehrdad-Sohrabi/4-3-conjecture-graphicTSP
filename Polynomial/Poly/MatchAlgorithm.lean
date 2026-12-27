import Poly.MatchBlossom
import Poly.MatchExist
import Poly.MatchCutLP

/-! # Matching decomposition on the labelled multigraph of the input

The only external mathematical primitive in this implementation is exact
linear optimization over a box with rational inequalities. Edmonds'
weighted perfect matching solver is the certified BSS implementation.
-/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching Finset
variable {G : MGraph} (hG : G.WF)

abbrev Labels (G : MGraph) := G.Edge ⊕ Vertex G

abbrev LPSolver (G : MGraph) := Linear.Solver (Linear.Rows (Labels G))
  (Linear.Cols (Vertex G) (Labels G))

variable (hd : 1 ≤ G.edges.length) (solve : LPSolver G)

def root (hG : G.WF) (hd : 1 ≤ G.edges.length) : Vertex G := left hG ⟨0,hd⟩

def oracle (hG : G.WF) (hd : 1 ≤ G.edges.length) (solve : LPSolver G) : Oracle G.Edge :=
  ⟨blossom G,Cuts.separate (left hG) (right hG) (root hG hd) (Linear.solveCut solve)
    (vertices G)⟩

def algorithm (hG : G.WF) (hd : 1 ≤ G.edges.length) (solve : LPSolver G)
    (x : Point G.Edge) (D : ℕ) := decompose (oracle hG hd solve) x D

variable {x : Point G.Edge} {D : ℕ}

theorem oracle_ok (h : Linear.Exact solve) (hx : Feasible (H hG) x) (hp : 0 < x.mass) :
    Correct (H hG) (oracle hG hd solve) := by
  have hpm := exists_matching hG hx hp
  exact ⟨certified hG hpm,fun z hz =>
    Cuts.separate_ok _ _ z _ _ _ (Linear.solveCut_ok h) vertices_cover (even_card hG hpm) hz⟩

theorem algorithm_ok (h : Linear.Exact solve) (hx : Feasible (H hG) x)
    (hs : Scaled D x) :
    Decomposes (H hG) x D (G.edges.length+1) (algorithm hG hd solve x D) := by
  have hd' : 1 ≤ Fintype.card G.Edge := by simpa using hd
  by_cases hp : x.mass = 0
  · unfold algorithm decompose
    rw [loop,ite_eq_left hp]
    exact empty_ok hd' hx hs hp _
  simpa only [algorithm,Fintype.card_fin] using
    decompose_ok (oracle_ok hG hd solve h hx (lt_of_le_of_ne hx.mass (Ne.symm hp))) hd' hx hs

theorem LP_calls (h : Linear.Exact solve) (hx : Feasible (H hG) x) (hs : Scaled D x) :
    (algorithm hG hd solve x D).separated * (Cuts.pairs (vertices G)).length ≤
      ((G.edges.length+1)*(2*G.edges.length+1)) * (G.verts.length*G.verts.length) := by
  apply Nat.mul_le_mul
  · simpa using (algorithm_ok hG hd solve h hx hs).separated
  simpa only [vertices_size] using Cuts.pairs_length (vertices G)

/-- No common denominator or matching is needed as additional data. -/
theorem short_list (h : Linear.Exact solve) (hx : Feasible (H hG) x) (hp : x.mass = 1) :
    let z := algorithm hG hd solve x (denom x)
    Coupling.Valid z.out ∧
    (∀ p ∈ z.out.cells, IsPerfectMatching G (· ∈ p.value)) ∧
    (∀ e, (Coupling.score (used e) z.out.cells : ℚ) = z.out.den * x.r e) ∧
    z.out.cells.length ≤ G.edges.length+1 ∧
    z.out.den.size ≤ (denom x).size + G.edges.length.size * (G.edges.length+1) ∧
    z.weighted ≤ (G.edges.length+1) * (G.edges.length+1) ∧
    z.separated ≤ (G.edges.length+1) * (2*G.edges.length+1) := by
  have hz := algorithm_ok hG hd solve h hx (denom_ok x)
  exact ⟨hz.valid hp,fun p hh => (perfect_iff hG _).mp (hz.perfect p hh),
    hz.marginal,hz.length,by simpa using hz.den_size,by simpa using hz.weighted,
    by simpa using hz.separated⟩

end Poly.Matching.Graph
