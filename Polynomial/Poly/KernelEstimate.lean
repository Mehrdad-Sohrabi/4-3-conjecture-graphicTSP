import Poly.KernelLaw

/-! # The exact adaptive estimate for a prescribed distribution

The application in the polynomial-time note requires a closed inequality
before choosing a cheapest witness. These two variants of AdaptiveSaving
keep the index type, the weights and every bit vector unchanged.
-/
namespace Poly.Kernel
open Finset GraphicTSP GraphicTSP.Matching Gap.Adaptive
open scoped Classical
noncomputable section
variable {V E X Y I : Type} [Fintype E] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {t : V} {J : MGraph} {φ : E → J.Edge}


def Estimate (A : Variations G t J φ X Y) [Fintype I] (p : I → ℝ) (B : I → J.Edge → Bool) : Prop :=
  ∃ (x : I → X) (y : I → Y),
    (∑ i, p i * (3 * (A.orient (x i) (y i)).size φ (B i))) ≤
      4 * (Fintype.card V : ℝ) - 6

variable (A : Variations G t J φ X Y)
variable [Fintype I] {p : I → ℝ} {B : I → J.Edge → Bool}

/-- On the distinguished outcome both spares change from missing to
selected. All other outcomes keep the original orientation. -/
theorem move_after (h : Law J p B) (k : I) (hk : p k = 1/6)
    (hC : Mixed A.C (fun e => B k e = false))
    (hD : Mixed A.D (fun e => B k e = false)) : Estimate A p B := by
  obtain ⟨⟨u,hu⟩,⟨u',hu'⟩⟩ := hC
  obtain ⟨⟨v,hv⟩,⟨v',hv'⟩⟩ := hD
  have hsave : (A.orient u' v').size φ (B k) = (A.orient u v).size φ (B k) - 4 := by
    have h₁ : B k (A.C u').spare = true := by simpa using hu'
    have h₂ : B k (A.D v').spare = true := by simpa using hv'
    rw [A.size_eq _ (h.perfect k),A.size_eq _ (h.perfect k)]
    simp only [fee,h₁,h₂,hu,hv,ite_true,Bool.false_eq_true,ite_false]
    ring
  let x (i : I) := if i = k then u' else u
  let y (i : I) := if i = k then v' else v
  refine ⟨x,y,?_⟩
  have hpoint (i : I) : p i * (3 * (A.orient (x i) (y i)).size φ (B i)) =
      p i * (3 * (A.orient u v).size φ (B i)) - (if i = k then 12 * p k else 0) := by
    by_cases hi : i = k
    · subst i; simp [x,y,hsave]; ring
    · simp [x,y,hi]
  rw [sum_congr rfl (fun i _ => hpoint i),sum_sub_distrib,
    (A.orient u v).mean p B h.total h.marginals]
  simp only [sum_ite_eq',mem_univ,ite_true]
  linarith

/-- Formula (5) when the event of an entirely selected source cycle
is empty. The sink choice is fixed throughout. -/
theorem move_source (h : Law J p B) (u : X) (v : Y)
    (hC : ∀ i, ∃ x, B i (A.C x).spare = true) : Estimate A p B := by
  choose x hx using hC
  refine ⟨x,fun _ => v,?_⟩
  have hf : (∑ i, p i * fee (B i) (A.C u).spare) = 1/3 := by
    have he : (∑ i, p i * fee (B i) (A.C u).spare) +
        (∑ i, if B i (A.C u).spare then p i else 0) = ∑ i, p i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by cases hi : B i (A.C u).spare <;> simp [fee,hi]
    rw [h.total,h.marginals] at he
    linarith
  have hpoint (i : I) : p i * (3 * (A.orient (x i) v).size φ (B i)) =
      p i * (3 * (A.orient u v).size φ (B i)) - 6 * (p i * fee (B i) (A.C u).spare) := by
    rw [A.size_eq _ (h.perfect i),A.size_eq _ (h.perfect i),
      show fee (B i) (A.C (x i)).spare = 0 by simp [fee,hx]]
    ring
  rw [sum_congr rfl (fun i _ => hpoint i),sum_sub_distrib,
    (A.orient u v).mean p B h.total h.marginals,← mul_sum,hf]
  linarith


end
end Poly.Kernel
