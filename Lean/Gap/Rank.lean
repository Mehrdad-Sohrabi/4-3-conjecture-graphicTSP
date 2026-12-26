import Gap.Perturb

/-!
# Counting fractional coordinates

For a symmetric zero-diagonal matrix, the number of fractional
coordinates above the diagonal is half the sum of fractional degrees.
A linearized system determining those coordinates must have at least
that many rows.
-/

namespace Gap

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {z : V → V → ℝ}

def fracRow (z : V → V → ℝ) (i : V) : Finset V :=
  univ.filter fun j => Frac (z i j)

@[simp] theorem mem_fracRow {i j : V} : j ∈ fracRow z i ↔ Frac (z i j) := by
  simp [fracRow]

/-- Dimension bound for any homogeneous system of rows determining the
fractional entries. No assumptions on the graph other than absence of loops. -/
theorem fractional_rank_bound (hs : ∀ i j, z i j = z j i) (h0 : ∀ i, z i i = 0)
    {R : Type} [Fintype R] (A : (V → V → ℝ) →ₗ[ℝ] (R → ℝ))
    (hinj : ∀ d, (∀ i j, d i j = d j i) → (∀ i j, ¬ Frac (z i j) → d i j = 0) →
      A d = 0 → d = 0) :
    (∑ i, (fracRow z i).card) ≤ 2 * Fintype.card R := by
  let e := Fintype.equivFin V
  let L := fun i j => e i < e j ∧ Frac (z i j)
  let E := {p : V × V // L p.1 p.2}
  let U := fun (f : E → ℝ) (i j : V) => if h : L i j then f ⟨(i,j), h⟩ else 0
  let B : (E → ℝ) →ₗ[ℝ] (V → V → ℝ) := {
    toFun := fun f i j => U f i j + U f j i
    map_add' := by
      intro f g
      funext i j
      simp only [Pi.add_apply, U]
      split_ifs <;> ring
    map_smul' := by
      intro a f
      funext i j
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, U]
      split_ifs <;> ring }
  have hB : ∀ f : E → ℝ, B f = 0 → f = 0 := by
    intro f hf
    funext p
    rcases p with ⟨⟨i,j⟩, h⟩
    change L i j at h
    have h' : ¬ L j i := fun hh => (not_lt.mpr h.1.le) hh.1
    have hij := congrFun (congrFun hf i) j
    change U f i j + U f j i = 0 at hij
    simpa [U, h, h'] using hij
  have hAB : Function.Injective (A.comp B) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply hB
    refine hinj (B f) (fun i j => add_comm (U f i j) (U f j i)) ?_ hf
    intro i j hij
    have h : ¬ L i j := fun h => hij h.2
    have h' : ¬ L j i := fun h => hij ((hs i j).symm ▸ h.2)
    change U f i j + U f j i = 0
    simp [U, h, h']
  have hcard := LinearMap.finrank_le_finrank_of_injective hAB
  rw [Module.finrank_pi, Module.finrank_pi] at hcard
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left 2 hcard)
  change _ = 2 * Fintype.card {p : V × V // L p.1 p.2}
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, two_mul]
  change _ = (∑ i, ∑ j, if L i j then 1 else 0) + ∑ i, ∑ j, if L i j then 1 else 0
  conv_rhs => rhs; rw [sum_comm]
  simp only [fracRow, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (e i) (e j) with h | h | h
  · simp [L, h, not_lt.mpr h.le]
  · have hij := e.injective h
    subst j
    simp [L, h0, Frac]
  · simp [L, h, not_lt.mpr h.le, hs j i]

namespace Incidence

def units (z : V → V → ℝ) (i : V) := univ.filter fun j => z i j = 1

lemma frac_mass {x : V → V → ℝ} (hz : PenaltyFeasible x z) (i : V) :
    deg z i = ∑ j ∈ fracRow z i, z i j + (units z i).card := by
  have hunit : ∑ j ∈ units z i, z i j = ((units z i).card : ℝ) := by
    rw [sum_congr (s₂ := units z i) (g := fun _ => (1 : ℝ)) rfl
      (fun j hj => (mem_filter.mp hj).2)]
    simp
  have hdis : Disjoint (fracRow z i) (units z i) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (mem_fracRow.mp hj).2.ne ((mem_filter.mp hj').2)
  rw [← hunit, ← sum_union hdis]
  refine (sum_subset (subset_univ _) ?_).symm
  intro j _ hj
  simp only [mem_union, mem_fracRow, units, mem_filter, mem_univ, true_and, not_or] at hj
  exact le_antisymm (not_lt.mp fun h => hj.1 ⟨h, lt_of_le_of_ne (hz.capped i j) hj.2⟩)
    (hz.nonneg i j)

lemma restrict_row {d : V → V → ℝ} (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0) (i : V) :
    deg d i = ∑ j ∈ fracRow z i, d i j := by
  exact (sum_subset (subset_univ _) fun j _ hj => hf i j (mt mem_fracRow.mpr hj)).symm

/-- A block of fractional entries with integral sum has at least two
members. When there are two, the sum is one. -/
lemma block_size {s : Finset V} {i : V} (hsub : s ⊆ fracRow z i) (hne : s.Nonempty)
    (hint : ∃ n : ℤ, ∑ j ∈ s, z i j = (n : ℝ)) :
    2 ≤ s.card ∧ (s.card = 2 → ∑ j ∈ s, z i j = 1) := by
  obtain ⟨n, hn⟩ := hint
  have hpos := sum_pos (f := z i) (fun j hj => (mem_fracRow.mp (hsub hj)).1) hne
  have hlt : ∑ j ∈ s, z i j < ∑ _j ∈ s, (1 : ℝ) := sum_lt_sum
    (fun j hj => (mem_fracRow.mp (hsub hj)).2.le)
    (hne.imp fun j hj => ⟨hj, (mem_fracRow.mp (hsub hj)).2⟩)
  rw [hn] at hpos hlt ⊢
  simp only [sum_const, nsmul_eq_mul, mul_one] at hlt
  have h1 : 0 < n := by exact_mod_cast hpos
  have h2 : n < (s.card : ℤ) := by exact_mod_cast hlt
  exact ⟨by omega, fun he => by rw [show n = 1 by omega, Int.cast_one]⟩

/-- Rank bound for split incidence rows and extra equations indexed by Q. -/
lemma rank_split {Q : Type} [Fintype Q] (hs : ∀ i j, z i j = z j i) (h0 : ∀ i, z i i = 0)
    (R : V → Finset (Finset V)) (T : Q → V × V × V)
    (hinj : ∀ d : V → V → ℝ, (∀ i j, d i j = d j i) → (∀ i j, ¬ Frac (z i j) → d i j = 0) →
      (∀ i, ∀ s ∈ R i, ∑ j ∈ s, d i j = 0) →
      (∀ q, d (T q).1 (T q).2.1 + d (T q).2.1 (T q).2.2 + d (T q).2.2 (T q).1 = 0) →
      d = 0) :
    (∑ i, (fracRow z i).card) ≤ 2 * ((∑ i, (R i).card) + Fintype.card Q) := by
  let A : (V → V → ℝ) →ₗ[ℝ] (((Σ i, ↥(R i)) ⊕ Q) → ℝ) := {
    toFun := fun d => Sum.elim (fun p => ∑ j ∈ p.2.val, d p.1 j)
      (fun q => d (T q).1 (T q).2.1 + d (T q).2.1 (T q).2.2 + d (T q).2.2 (T q).1)
    map_add' := by
      intro d e
      funext p
      cases p <;> simp [sum_add_distrib] ; ring
    map_smul' := by
      intro a d
      funext p
      cases p <;> simp [Finset.mul_sum, mul_add] }
  have hb := fractional_rank_bound hs h0 A (fun d hd hf h => hinj d hd hf
    (fun i s hsi => congrFun h (.inl ⟨i, s, hsi⟩)) (fun q => congrFun h (.inr q)))
  simpa [Fintype.card_sum, Fintype.card_sigma] using hb

end Incidence
end
end Gap
