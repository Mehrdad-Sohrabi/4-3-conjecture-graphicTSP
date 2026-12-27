import Gap.FourThirds
import Poly.Budget
import Poly.BlockGlobal

/-! # Consequences using the unconditional integrality theorem
The singleton result is existential. Only bounded_blocks and assemble
give machines. In the latter the two local functions and their joint
specification are explicit premises.
-/

namespace Poly
open GraphicTSP Turing.MultiTapeTM

theorem ordered_exists {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hc : G.Connected) : ∃ ys : Menu, HasLaw G ys ∧ ys.length = 1 := by
  have hN : 4 ≤ Fintype.card (Fin n) := by simpa
  obtain ⟨x,hx,he⟩ := Gap.LP_attained ((Gap.feasible_iff_connected (by omega :
      2 ≤ Fintype.card (Fin n))).mpr hc)
  obtain ⟨t,ht,hcst⟩ := Gap.graphic_tsp_tour hN hx
  rw [he] at hcst
  exact ⟨[encodeMatrix G t],of_matrix ht _ (by simp) hcst,rfl⟩

namespace Block

theorem blockBound : Gap.BlockBound := Gap.block_of_rounding Gap.cover_rounding

/-- A uniform algorithm for every fixed cap on the edges per block. -/
theorem bounded_blocks (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (tour (exactBlock k)) ∧
    ∀ {m : ℕ} (F : SimpleGraph (Fin m)), 4 ≤ m → F.Connected →
    Bounded F k ∨ 3*(m:ℝ) ≤ 2*Gap.LP F + 1 →
    IsTourOutput F (tour (exactBlock k) (graphInput F)) ∧
    ((tour (exactBlock k) (graphInput F)).length : ℤ) ≤ ⌊4 * (Gap.LP F - 1) / 3⌋ :=
  bounded blockBound k

/-- A sufficient local algorithmic condition for the unrestricted theorem. -/
theorem assemble {make : Prepare} {restore : Expand}
    (hm : ComputableInPolyTime make encCall Charges.encIn)
    (hr : ComputableInPolyTime restore (encPair encCall encBoolList) (encList encUnary))
    (hs : Ready make restore) : Solves (tour (procedure make restore)) :=
  result blockBound hm hr hs

end Block
end Poly
