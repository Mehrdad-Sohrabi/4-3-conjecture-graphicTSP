import Poly.MatchMagnitudes
import Poly.LPEncoded

/-! # Signed-binary input lengths for every pair-cut call -/
namespace Poly.Matching
open Finset Poly.Face Cslib.Complexity Turing.MultiTapeTM

def cutBits (m n B : ℕ) := 2 * wireSize n m 3 + 1 + n * (2 * (B+1) + 1)

theorem cap_size (K d v : ℕ) :
    (capBound K d v).size ≤ (1 + K.size * (d+1)) + (v+1).size := by
  refine (size_mul _ _).trans (Nat.add_le_add_right ?_ _)
  simpa using product_size 1 K (d+1)

theorem render_cost {I J : Type} {m n B L : ℕ} (r : Fin m ≃ I) (e : Fin n ≃ J)
    (A : MatrixLP I J) (c : J → ℤ)
    (h : ∀ i, (∀ j, |(A i).1 j| ≤ 3) ∧ |(A i).2| ≤ 3)
    (hc : ∀ j, |c j| ≤ (B:ℤ)) (hl : B.size ≤ L) :
    (optimizationInput ((n,render r e A),coeffs e c)).length ≤ cutBits m n L := by
  have ho : (encList encIntBin (coeffs e c)).length ≤ n * (2 * (L+1) + 1) := by
    refine (length_encList_le encIntBin (coeffs e c) (b:=L+1) ?_).trans (by simp)
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    have hle : (c (e i)).natAbs ≤ B := by
      exact_mod_cast (show ((c (e i)).natAbs : ℤ) ≤ B by rw [Int.natCast_natAbs];exact hc _)
    rw [length_encIntBin]
    exact Nat.add_le_add_right ((Nat.size_le_size hle).trans hl) _
  rw [optimizationInput,length_encPair,cutBits]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (render_feasibility (B:=3) r e A h)) _) ho

namespace Linear
open Cuts
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
  {K : ℕ} {x : Point E}

def cutData (i : Index (Rows E)) (j : Index (Cols V E)) (a b : E → V)
    (z : Point E) (s t : V) :=
  let L := matrix a b z s t
  ((j.size,render (i.either (j.pair Index.bit)).atIndex j.atIndex (integerMatrix L)),
    coeffs j.atIndex (objective L))

theorem cut_size (i : Index (Rows (E ⊕ V))) (j : Index (Cols V (E ⊕ V)))
    (a b : E → V) (hx : Poly.Matching.Small K x) (r s t : V) :
    (optimizationInput (cutData i j (leftEnd a) (rightEnd b r) (perturbed V x) s t)).length ≤
      cutBits (i.size + j.size * 2) j.size
        (1 + K.size * (Fintype.card E+1) + (Fintype.card V+1).size) := by
  let L := matrix (leftEnd a) (rightEnd b r) (perturbed V x) s t
  let B := capBound K (Fintype.card E) (Fintype.card V)
  have hp (u : Cols V (E ⊕ V)) : BoundedInt B (L.obj u) := by
    cases u with
    | inl _ => exact ⟨0,by simp [L,matrix]⟩
    | inr e => exact perturbed_bound hx e
  have hc := (bounded_row (u:=⟨L.obj,0⟩) hp ⟨0,by simp⟩).1
  exact render_cost (i.either (j.pair Index.bit)).atIndex j.atIndex (integerMatrix L)
    (objective L) (matrix_bounds _ _ _ _ _) hc (cap_size _ _ _)

end Linear
end Poly.Matching
