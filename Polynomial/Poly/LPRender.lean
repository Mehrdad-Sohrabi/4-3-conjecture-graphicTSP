import Poly.LPIndex
import CslibFrontier.Computability.Complexity.Problems.LinearProgramming

/-! Transfer an indexed integer matrix to the finite list interface. -/
namespace Poly.Face
open Finset Matrix Cslib.Complexity
variable {I J : Type} {m n : ℕ}

def render (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) : List LinearInequality :=
  List.ofFn fun k => ⟨coeffs e (A (r k)).1, (A (r k)).2⟩

theorem render_shape (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) :
    (render r e A).length = m ∧ ∀ row ∈ render r e A, row.coeffs.length = n := by
  refine ⟨List.length_ofFn,?_⟩
  intro row h
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
  exact coeffs_length _ _

theorem render_size {M B : ℤ} (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J)
    (h : ∀ i, (∀ j, |(A i).1 j| ≤ M) ∧ |(A i).2| ≤ B) :
    ∀ row ∈ render r e A, (∀ a ∈ row.coeffs, |a| ≤ M) ∧ |row.bound| ≤ B := by
  intro row hrow
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hrow
  refine ⟨?_,(h _).2⟩
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact (h _).1 _

def sat (C : List LinearInequality) (x : Fin n → ℝ) : Prop :=
  (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
    fun i => (LPFeasibility.rhs C i : ℝ)

theorem sat_iff {C : List LinearInequality} {x : Fin n → ℝ} :
    sat C x ↔ ∀ row ∈ C, (∑ j : Fin n, (row.coeffs.getD j.val 0 : ℝ) * x j) ≤ row.bound := by
  constructor
  · intro h row hrow
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hrow
    exact h ⟨i,hi⟩
  exact fun h i => h _ (List.getElem_mem i.isLt)

theorem sat_rat {C : List LinearInequality} {x : Fin n → ℚ}
    (h : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
      fun i => (LPFeasibility.rhs C i : ℚ)) : sat C (fun j => (x j : ℝ)) := by
  intro i
  have hi := h i
  simp only [mulVec,dotProduct,Matrix.map_apply] at hi ⊢
  exact_mod_cast hi

variable [Fintype J]

theorem render_sat (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) (x : Fin n → ℝ) :
    sat (render r e A) x ↔ satisfies A (x ∘ e.symm) := by
  rw [sat_iff]
  constructor
  · intro h i
    obtain ⟨k,rfl⟩ := r.surjective i
    have he := h _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
    change (∑ j : Fin n, ((coeffs e (A (r k)).1).getD j.val 0 : ℝ) * x j) ≤ _ at he
    rwa [linear_eq] at he
  intro h row hrow
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hrow
  exact (linear_eq e _ x).trans_le (h (r k))

theorem render_input (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) (w : J → ℝ) :
    sat (render r e A) (w ∘ e) ↔ satisfies A w := by
  rw [render_sat]
  simp [Function.comp_def]

theorem render_iff (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J) :
    (∃ x : Fin n → ℝ, sat (render r e A) x) ↔ ∃ w, satisfies A w := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(render_sat _ _ _ _).mp hx⟩
  rintro ⟨w,hw⟩
  exact ⟨_,(render_input r e A w).mpr hw⟩

end Poly.Face
