import Poly.LPTransfer
import PaperLib.Optimization.LinearProgramming.EllipsoidLP

/-! The actual finite-precision rational ellipsoid implementation discharges
both interface conditions. No oracle hypothesis is needed below. -/
namespace Poly.Face
open Finset Matrix Cslib.Complexity PaperLib.Optimization.EllipsoidLP
variable {I J : Type} {m n : ℕ}

def decideIndexed (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) : Bool :=
  lpFeasible n (render r e A)

def solveIndexed (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) (c : J → ℤ) : J → ℚ :=
  decodeQ e ((lpMinimize n (render r e A) (coeffs e c)).getD [])

variable [Fintype J]
variable (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) (c : J → ℤ)

theorem decideIndexed_spec :
    decideIndexed r e A = true ↔ ∃ u, satisfies A u :=
  (lpFeasible_eq_true_iff _ _).trans (render_iff r e A)

theorem solveIndexed_spec (h : ∃ u, Minimizes A c u) :
    Minimizes A c (rvec (solveIndexed r e A c)) := by
  have hfeas := (render_iff r e A).mpr (show ∃ u, satisfies A u from ⟨_,h.choose_spec.1⟩)
  obtain ⟨w,he,_,hw,hmin⟩ := lpMinimize_spec n (render r e A) (coeffs e c)
    hfeas (render_bdd r e A c h)
  rw [solveIndexed,he]
  exact render_min r e A c w hw hmin

/-- Adapter for arbitrary finite types. The separate index-based version
takes concrete orderings, giving an executable specialization for Fin n. -/
noncomputable def ellipsoid : Optimize where
  test {_ _} _ _ := decideIndexed (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  solve {_ _} _ _ := solveIndexed (Fintype.equivFin _).symm (Fintype.equivFin _).symm

theorem ellipsoid_correct : Correct ellipsoid :=
  ⟨fun A => decideIndexed_spec _ _ A, fun A c h => solveIndexed_spec _ _ A c h⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
open Gap

theorem ellipsoid_block (hg : TwoConnected G)
    (hn : 4 ≤ Fintype.card V) (s : V) {D : List (V × V)} (hd : Enumerates G D) :
    let x := realify (block ellipsoid G s D).1
    let z := realify (block ellipsoid G s D).2
    Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
      penalty z ≤ 2 * (LP G - Fintype.card V) :=
  block_correct ellipsoid_correct hg hn s hd

end Poly.Face
