import Gap.Rank

/-!
# Splitting tight low triangles with unit bases

At each center we keep a separate row for every constrained pair of
fractional entries. These pairs are disjoint. If the remaining fractional
entries have positive integral sum we keep a final row for them.
-/

namespace Gap.Incidence

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z : V → V → ℝ} {i j k : V} {s : Finset V}

def pairs (x z : V → V → ℝ) (i : V) : Finset (Finset V) :=
  univ.filter fun s => ∃ j k, s = {j, k} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    deg x i < 3 ∧ deg x j < 3 ∧ deg x k < 3 ∧ Frac (z i j) ∧ Frac (z i k) ∧
    z j k = 1 ∧ z i j + z i k = 1

def rest (x z : V → V → ℝ) (i : V) :=
  fracRow z i \ (pairs x z i).biUnion id

def kept (x z : V → V → ℝ) (i : V) : Prop :=
  (rest x z i).Nonempty ∧ ∃ n : ℤ, ∑ j ∈ rest x z i, z i j = (n : ℝ)

def rows (x z : V → V → ℝ) (i : V) : Finset (Finset V) :=
  if kept x z i then insert (rest x z i) (pairs x z i) else pairs x z i

lemma pair_sub (hs : s ∈ pairs x z i) : s ⊆ fracRow z i := by
  obtain ⟨j, k, rfl, _, _, _, _, _, _, hj, hk, _⟩ := (mem_filter.mp hs).2
  intro a ha
  rcases mem_insert.mp ha with rfl | h
  · exact mem_fracRow.mpr hj
  · exact mem_fracRow.mpr ((mem_singleton.mp h).symm ▸ hk)

lemma pair_mass (hs : s ∈ pairs x z i) : ∑ j ∈ s, z i j = 1 := by
  obtain ⟨j, k, rfl, _, _, hjk, _, _, _, _, _, _, he⟩ := (mem_filter.mp hs).2
  rwa [sum_pair hjk]

lemma pair_card (hs : s ∈ pairs x z i) : s.card = 2 := by
  obtain ⟨j, k, rfl, _, _, hjk, _⟩ := (mem_filter.mp hs).2
  simp [hjk]

lemma pair_at (hz : PenaltyOptimal x z) (hs : s ∈ pairs x z i) (hj : j ∈ s) :
    ∃ k, s = {j, k} ∧ j ≠ k ∧ i ≠ j ∧ i ≠ k ∧ deg z j ≤ 2 ∧ Frac (z i j) ∧ z j k = 1 := by
  obtain ⟨a, b, rfl, hia, hib, hab, hi, ha, hb, fa, fb, hu, _⟩ := (mem_filter.mp hs).2
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ⟨b, rfl, hab, hia, hib,
      hz.low_degree hia.symm ha hi (by rw [hz.symm]; exact fa.1), fa, hu⟩
  · exact ⟨a, pair_comm _ _, hab.symm, hib, hia,
      hz.low_degree hib.symm hb hi (by rw [hz.symm]; exact fb.1), fb, by rw [hz.symm]; exact hu⟩

lemma mass_le (hz : PenaltyFeasible x z) (i : V) (s : Finset V) :
    ∑ j ∈ s, z i j ≤ deg z i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hz.nonneg i j

lemma mass_lt (hz : PenaltyFeasible x z) (hj : j ∉ s) (hp : 0 < z i j) :
    ∑ k ∈ s, z i k < deg z i :=
  sum_lt_sum_of_subset (subset_univ _) (mem_univ _) hj hp fun k _ _ => hz.nonneg i k

lemma pair_disjoint (hz : PenaltyOptimal x z) (i : V) :
    (↑(pairs x z i) : Set (Finset V)).PairwiseDisjoint id := by
  intro s hs t ht hst
  apply disjoint_left.mpr
  intro j hj hj'
  obtain ⟨a, rfl, _, _, hia, hd, hf, ha⟩ := pair_at hz hs hj
  obtain ⟨b, rfl, _, _, hib, _, _, hb⟩ := pair_at hz ht hj'
  have hab : a ≠ b := by intro h; subst a; exact hst rfl
  have hp := mass_lt hz.toPenaltyFeasible (by simp [hia, hib] : i ∉ ({a, b} : Finset V))
    (by rw [hz.symm]; exact hf.1 : 0 < z j i)
  rw [sum_pair hab, ha, hb] at hp
  linarith

lemma pairs_sub (x z : V → V → ℝ) (i : V) :
    (pairs x z i).biUnion id ⊆ fracRow z i := by
  intro j hj
  obtain ⟨s, hs, hsj⟩ := mem_biUnion.mp hj
  exact pair_sub hs hsj

lemma row_disjoint (hz : PenaltyOptimal x z) (i : V) :
    (↑(rows x z i) : Set (Finset V)).PairwiseDisjoint id := by
  unfold rows
  split
  · rw [coe_insert]
    apply (pair_disjoint hz i).insert
    intro s hs _
    exact disjoint_left.mpr fun j hj hj' =>
      (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨s, hs, hj'⟩)
  · exact pair_disjoint hz i

lemma row_blocks (hs : s ∈ rows x z i) :
    s ⊆ fracRow z i ∧ s.Nonempty ∧ ∃ n : ℤ, ∑ j ∈ s, z i j = (n : ℝ) := by
  have hp (h : s ∈ pairs x z i) : s ⊆ fracRow z i ∧ s.Nonempty ∧
      ∃ n : ℤ, ∑ j ∈ s, z i j = (n : ℝ) :=
    ⟨pair_sub h, card_pos.mp (by rw [pair_card h]; decide), 1, by rw [pair_mass h, Int.cast_one]⟩
  unfold rows at hs
  split at hs
  · rename_i h
    rcases mem_insert.mp hs with rfl | h'
    · exact ⟨sdiff_subset, h⟩
    · exact hp h'
  · exact hp hs

lemma pairs_rows (x z : V → V → ℝ) (i : V) : pairs x z i ⊆ rows x z i := by
  unfold rows
  split
  · exact subset_insert _ _
  · exact Subset.rfl

lemma rows_sub (x z : V → V → ℝ) (i : V) :
    (rows x z i).biUnion id ⊆ fracRow z i := by
  intro j hj
  obtain ⟨s, hs, hsj⟩ := mem_biUnion.mp hj
  exact (row_blocks hs).1 hsj

lemma row_lb (hz : PenaltyOptimal x z) (i : V) :
    2 * (rows x z i).card ≤ ((rows x z i).biUnion id).card := by
  rw [card_biUnion (row_disjoint hz i)]
  calc
    _ = ∑ _s ∈ rows x z i, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun s hs => by
      obtain ⟨h, h', h''⟩ := row_blocks hs
      exact (block_size h h' h'').1

lemma row_cap (hz : PenaltyOptimal x z) (i : V) :
    2 * (rows x z i).card ≤ (fracRow z i).card :=
  (row_lb hz i).trans (card_le_card (rows_sub x z i))

lemma row_complete (hz : PenaltyOptimal x z) {i : V}
    (he : 2 * (rows x z i).card = (fracRow z i).card) :
    (rows x z i).biUnion id = fracRow z i ∧ ∀ s ∈ rows x z i,
      s.card = 2 ∧ ∑ j ∈ s, z i j = 1 := by
  have hcov := eq_of_subset_of_card_le (rows_sub x z i) (he ▸ row_lb hz i)
  refine ⟨hcov, ?_⟩
  rw [← hcov, card_biUnion (row_disjoint hz i)] at he
  have hp (s) (hs : s ∈ rows x z i) : 2 ≤ s.card ∧ (s.card = 2 → ∑ j ∈ s, z i j = 1) :=
    (block_size (row_blocks hs).1 (row_blocks hs).2.1 (row_blocks hs).2.2)
  have hh : (∑ _s ∈ rows x z i, 2) = ∑ s ∈ rows x z i, s.card := by
    simpa [Nat.mul_comm] using he
  intro s hs
  have h := (sum_eq_sum_iff_of_le (fun s hs => (hp s hs).1)).mp hh s hs
  exact ⟨h.symm, (hp s hs).2 h.symm⟩

lemma degree_rows (hz : PenaltyOptimal x z) {d : V → V → ℝ}
    (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (hr : ∀ i, ∀ s ∈ rows x z i, ∑ j ∈ s, d i j = 0)
    (i : V) (hi : deg z i = 2 ∨ deg z i = 3) : deg d i = 0 := by
  have hp : ∑ j ∈ (pairs x z i).biUnion id, d i j = 0 := by
    rw [sum_biUnion (pair_disjoint hz i)]
    exact sum_eq_zero fun s hs => hr i s (pairs_rows x z i hs)
  have hm : ∑ j ∈ (pairs x z i).biUnion id, z i j = ((pairs x z i).card : ℝ) := by
    rw [sum_biUnion (pair_disjoint hz i)]
    calc
      _ = ∑ _s ∈ pairs x z i, (1 : ℝ) := sum_congr rfl fun s hs => pair_mass hs
      _ = _ := by simp
  rw [restrict_row hf, ← sum_sdiff (pairs_sub x z i), hp, add_zero]
  change ∑ j ∈ rest x z i, d i j = 0
  by_cases h : (rest x z i).Nonempty
  · have hk : kept x z i := by
      refine ⟨h, ?_⟩
      obtain ⟨n, hn⟩ : ∃ n : ℤ, deg z i = (n : ℝ) := by
        rcases hi with h | h
        · exact ⟨2, by norm_num [h]⟩
        · exact ⟨3, by norm_num [h]⟩
      refine ⟨n - (units z i).card - (pairs x z i).card, ?_⟩
      rw [rest, sum_sdiff_eq_sub (pairs_sub x z i), hm]
      push_cast
      linarith only [hn, frac_mass hz.toPenaltyFeasible i]
    exact hr i _ (by simp [rows, hk])
  · simp [not_nonempty_iff_eq_empty.mp h]

end
end Gap.Incidence
