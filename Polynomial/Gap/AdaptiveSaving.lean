import Gap.AdaptiveOrder

/-! # Adapting the two meeting points to the selected edges

A single atom of weight greater than one twelfth already suffices to
improve the integer numerator by two. For primitive kernels we supply
one of weight one sixth. There is also a one-cycle argument when no
two-factor contains the entire source cycle.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
noncomputable section

variable {V E X Y I : Type} [Fintype E] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {t : V} {J : MGraph} {φ : E → J.Edge}

structure Law (J : MGraph) {I : Type} [Fintype I] (p : I → ℝ) (B : I → J.Edge → Bool) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  perfect : ∀ i, IsPerfectMatching J (fun j => B i j = false)
  marginals : ∀ j, (∑ i, if B i j then p i else 0) = 2/3

def Mixed (C : X → Turn J) (M : J.Edge → Prop) : Prop :=
  (∃ x, M (C x).spare) ∧ (∃ x, ¬M (C x).spare)

/-- A law with a choice of both meeting points for every outcome. -/
def Saving (A : Variations G t J φ X Y) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → J.Edge → Bool) (x : I → X) (y : I → Y),
    Law J p B ∧ (∑ i, p i * (3 * (A.orient (x i) (y i)).size φ (B i))) <
      4 * (Fintype.card V : ℝ) - 5

variable (A : Variations G t J φ X Y)
variable [Fintype I] {p : I → ℝ} {B : I → J.Edge → Bool}

/-- On the distinguished outcome both spares change from missing to
selected. All other outcomes keep the original orientation. -/
theorem move_after (h : Law J p B) (k : I) (hk : 1/12 < p k)
    (hC : Mixed A.C (fun e => B k e = false))
    (hD : Mixed A.D (fun e => B k e = false)) : Saving A := by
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
  refine ⟨I,inferInstance,p,B,x,y,h,?_⟩
  have hpoint (i : I) : p i * (3 * (A.orient (x i) (y i)).size φ (B i)) =
      p i * (3 * (A.orient u v).size φ (B i)) - (if i = k then 12 * p k else 0) := by
    by_cases hi : i = k
    · subst i; simp [x,y,hsave]; ring
    · simp [x,y,hi]
  rw [sum_congr rfl (fun i _ => hpoint i),sum_sub_distrib,
    (A.orient u v).mean p B h.total h.marginals]
  simp only [sum_ite_eq',mem_univ,ite_true]
  linarith

/-- Given a perfect matching with both statuses on each cycle, the
required law and adaptive choices exist. -/
theorem saving_of_matching (h : Primitive J) {M : J.Edge → Prop}
    (hM : IsPerfectMatching J M) (hC : Mixed A.C M) (hD : Mixed A.D M) : Saving A := by
  obtain ⟨I,inst,p,B,k,hp,hs,hb,hm,hk,he⟩ := prescribed_mass h hM
  have he' : (fun e => B k e = false) = M := funext fun e => propext (he e)
  exact move_after A ⟨hp,hs,hb,hm⟩ k (by rw [hk]; norm_num) (he' ▸ hC) (he' ▸ hD)

/-- Formula (5) when the event of an entirely selected source cycle
is empty. The sink choice is fixed throughout. -/
theorem move_source (h : Law J p B) (u : X) (v : Y)
    (hC : ∀ i, ∃ x, B i (A.C x).spare = true) : Saving A := by
  choose x hx using hC
  refine ⟨I,inferInstance,p,B,x,fun _ => v,h,?_⟩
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

/-- An open interval of width one sharpens to the desired closed
inequality because all realized prices count copies. -/
theorem integer_saving {m n : ℕ} (h : (m : ℝ) < 4 * (n : ℝ) - 5) :
    (m : ℝ) ≤ 4 * (n : ℝ) - 6 := by
  have hm : m + 5 < 4 * n := by exact_mod_cast (show (m : ℝ) + 5 < 4 * n by linarith)
  have hm' : (m : ℝ) + 6 ≤ 4 * n := by exact_mod_cast (show m + 6 ≤ 4 * n by omega)
  linarith

omit [Fintype V] in
theorem Order.size_nat (O : Order G t E) (φ : E → J.Edge) (B : J.Edge → Bool) :
    ∃ n : ℕ, O.size φ B = n := by
  exact ⟨∑ e, Labelled.copies O.reserve (fun e => B (φ e)) e,by simp [size]⟩

end
end Gap.Adaptive
