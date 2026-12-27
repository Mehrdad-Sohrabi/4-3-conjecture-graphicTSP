import Poly.InsidePool

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Circle

def omitted (A B : Bool) : Fin 3 := if A then (if B then 2 else 1) else 0

theorem three_saturated {I : Type} [Fintype I] {p : I → ℝ} {A B D : I → Bool}
    (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1)
    (ha : Marginal p A (2/3)) (hb : Marginal p B (2/3)) (hd : Marginal p D (2/3))
    (hh : ∀ i, Saturated (A i) (B i) (D i) ∨
      A i = false ∧ B i = false ∧ D i = false) :
    (∀ i, Saturated (A i) (B i) (D i)) ∧
    ∀ j : Fin 3, (∑ i, if omitted (A i) (B i) = j then p i else 0) = 1/3 := by
  let F (i : I) := p i * ((A i).toNat : ℝ) + p i * ((B i).toNat : ℝ) + p i * ((D i).toNat : ℝ)
  have he : ∑ i, F i = ∑ i, p i * 2 := by
    simp only [F,sum_add_distrib,marginal_real ha,marginal_real hb,marginal_real hd,← sum_mul,ht]
    norm_num
  have hl (i) (_ : i ∈ univ) : F i ≤ p i * 2 := by
    rcases hh i with h|⟨h,g,f⟩
    · have hz : ((A i).toNat : ℝ) + (B i).toNat + (D i).toNat = 2 := by
        exact_mod_cast (show (A i).toNat + (B i).toNat + (D i).toNat = 2 from h)
      unfold F
      rw [← mul_add,← mul_add,hz]
    simp [F,h,g,f,(hp i).le]
  have hs (i) : Saturated (A i) (B i) (D i) := by
    apply (hh i).resolve_right
    rintro ⟨h,g,f⟩
    have hz := (sum_eq_sum_iff_of_le hl).mp he i (mem_univ _)
    simp [F,h,g,f,(hp i).ne'] at hz
  refine ⟨hs,?_⟩
  intro j
  have zero (i) : omitted (A i) (B i) = 0 ↔ (!A i) = true := by
    cases A i <;> cases B i <;> decide
  have one (i) : omitted (A i) (B i) = 1 ↔ (!B i) = true := by
    have h := hs i
    unfold Saturated at h; revert h
    cases A i <;> cases B i <;> cases D i <;> decide
  have two (i) : omitted (A i) (B i) = 2 ↔ (!D i) = true := by
    have h := hs i
    unfold Saturated at h; revert h
    cases A i <;> cases B i <;> cases D i <;> decide
  fin_cases j
  · change (∑ i, if omitted (A i) (B i) = 0 then p i else 0) = _
    simp_rw [zero]; exact missing_bit ht ha
  · change (∑ i, if omitted (A i) (B i) = 1 then p i else 0) = _
    simp_rw [one]; exact missing_bit ht hb
  · change (∑ i, if omitted (A i) (B i) = 2 then p i else 0) = _
    simp_rw [two]; exact missing_bit ht hd

end Poly.Layout.Physical
