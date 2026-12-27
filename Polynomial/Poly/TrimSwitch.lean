import Poly.Trim

/-! Local switch and charging lemmas adapted from Gap.Slots. Here they
are used for the explicit scan instead of the minimum over all markings. -/
noncomputable section
namespace Poly.Trim
open Gap Gap.Slots Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {U F : SimpleGraph V} {cap : V → ℕ} {m : V → Finset V}

private lemma internal_even (hm : Full U cap m) (A : Finset V) :
    Even (∑ i ∈ A, (kept m i ∩ A).card) := by
  let f := fun i => Fintype.equivFin V i
  let w := fun i j => if j ∈ kept m i ∧ f i < f j then 1 else (0:ℕ)
  have pair (i j : V) : (if j ∈ kept m i then 1 else (0:ℕ)) = w i j + w j i := by
    have hinj : Function.Injective f := (Fintype.equivFin V).injective
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · simp [w,h,not_lt.mpr h.le]
    · have hne : i ∉ kept m i := fun hi =>
        (mem_neigh.mp (hm.subset i (mem_kept.mp hi).1)).ne rfl
      rw [hinj h]
      simp [w,show j ∉ kept m j by rwa [← hinj h]]
    · simp [w,h,not_lt.mpr h.le,and_comm]
  have heq (i : V) :
      (kept m i ∩ A).card = ∑ j ∈ A, (w i j + w j i) := by
    simp_rw [← pair i]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, inter_comm]
  simp_rw [heq, sum_add_distrib]
  exact ⟨∑ i ∈ A, ∑ j ∈ A, w i j, by congr 1; exact sum_comm⟩

variable {S : Finset V}

/-- Every mark at a cycle vertex is already retained and stays in the cycle. -/
theorem saturated (hm : Full U cap m) (hc : ∀ v, cap v ≤ 2) (hS : Closed m S)
    {i : V} (hi : i ∈ S) : kept m i = m i := by
  refine eq_of_subset_of_card_le (filter_subset _ _) ?_
  rw [hm.card, (hS i hi).1]
  exact (min_le_left _ _).trans (hc i)

/-- Changing only the marks at v cannot introduce any new cycle that avoids v. -/
theorem away {m' : V → Finset V} {v : V} (hm : Full U cap m)
    (hc : ∀ i, cap i ≤ 2) (he : ∀ i, i ≠ v → m' i = m i)
    (hS : Closed m' S) (hv : v ∉ S) : Closed m S := by
  intro i hi
  have hs : kept m' i ⊆ kept m i := by
    intro j hj
    have hjS := (hS i hi).2 hj
    rw [mem_kept, he i (by grind), he j (by grind)] at hj
    exact mem_kept.mpr hj
  have heq : kept m' i = kept m i :=
    eq_of_subset_of_card_le hs (by rw [(hS i hi).1]; exact (hm.kept_le i).trans (hc i))
  rw [← heq]
  exact hS i hi

/-- A switch cannot leave v on a new cycle: the intersection with the old
one would have exactly one vertex of odd internal degree. -/
theorem broken {m' : V → Finset V} {v a b : V} (hm : Full U cap m)
    (hm' : Full U cap m') (hc : ∀ i, cap i ≤ 2) (he : ∀ i, i ≠ v → m' i = m i)
    (hv' : m' v = {a,b}) (ha : a ∈ S) (hb : b ∉ m v)
    (hS : Closed m S) (hv : v ∈ S) {T : Finset V} (hT : Closed m' T) : v ∉ T := by
  intro hvT
  let A := S ∩ T
  have hvA : v ∈ A := mem_inter.mpr ⟨hv,hvT⟩
  have hkv : kept m' v = {a,b} := (saturated hm' hc hT hvT).trans hv'
  have hbn : b ∉ S := by
    intro hbS
    have hbk : b ∈ kept m' v := by rw [hkv]; simp
    have hne : b ≠ v := (mem_neigh.mp (hm'.subset v (mem_kept.mp hbk).1)).ne.symm
    have hvb := (mem_kept.mp hbk).2
    rw [he b hne, ← saturated hm hc hS hbS] at hvb
    exact hb (mem_kept.mp hvb).2
  have h1 : kept m' v ∩ A = {a} := by
    have hA : a ∈ A := mem_inter.mpr ⟨ha,(hT v hvT).2 (by rw [hkv]; simp)⟩
    have hbA : b ∉ A := fun h => hbn (mem_inter.mp h).1
    rw [hkv]
    ext i
    simp
    grind
  have h2 (i : V) (hi : i ∈ A.erase v) : (kept m' i ∩ A).card = 2 := by
    obtain ⟨hne,hiA⟩ := mem_erase.mp hi
    obtain ⟨hiS,hiT⟩ := mem_inter.mp hiA
    have hsub : kept m' i ⊆ A := by
      have hs : kept m' i ⊆ S := by
        rw [saturated hm' hc hT hiT, he _ hne, ← saturated hm hc hS hiS]
        exact (hS i hiS).2
      exact subset_inter hs (hT i hiT).2
    rw [inter_eq_left.mpr hsub]
    exact (hT i hiT).1
  have h := internal_even hm' A
  rw [← sum_erase_add _ _ hvA, h1, card_singleton, sum_congr rfl h2,
    sum_const, smul_eq_mul, Nat.even_iff] at h
  omega

private theorem leaf {v a : V}
    (hcorner : ∀ i j, F.Adj i j → cap i = 1 ∧ (neigh U i).card ≤ 1)
    (he : Exception U F v) (ha : a ∈ neigh U v) :
    cap a = 1 ∧ (neigh U a).card ≤ 1 := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((neigh U v).erase a).card by
    rw [card_erase_of_mem ha,he.1]; decide)
  obtain ⟨hba,hb'⟩ := mem_erase.mp hb
  exact hcorner _ _ (he.2 a ha b hb' hba.symm)

private theorem leaf_unique {v a w : V}
    (hcorner : ∀ i j, F.Adj i j → cap i = 1 ∧ (neigh U i).card ≤ 1)
    (he : Exception U F v) (ha : U.Adj v a) (hw : U.Adj w a) : v = w :=
  card_le_one.mp (leaf hcorner he (mem_neigh.mpr ha)).2 v (mem_neigh.mpr ha.symm)
    w (mem_neigh.mpr hw.symm)

/-- Each exceptional center misses a leaf. This leaf has a vacant slot,
so replacing the entire component by a paid cycle fits the slot budget. -/
theorem charge_exceptions (hm : Full U cap m) (hc : ∀ i, cap i ≤ 2)
    (hcorner : ∀ i j, F.Adj i j → cap i = 1 ∧ (neigh U i).card ≤ 1) :
    (centers U F).card ≤ ∑ i ∈ removed U F, (cap i - (kept m i).card) := by
  have hex (v : ↥(centers U F)) : ∃ a, U.Adj v a ∧ a ∉ m v := by
    have he := (mem_filter.mp v.property).2
    have hlt : (m v).card < (neigh U v).card := by
      rw [hm.card, he.1]
      exact lt_of_le_of_lt (min_le_left _ _) (Nat.lt_succ_of_le (hc _))
    obtain ⟨a,ha,hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a,mem_neigh.mp ha,hnot⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro v w he
    exact Subtype.ext (leaf_unique hcorner (mem_filter.mp v.property).2 (hf v).1
      (he.symm ▸ (hf w).1))
  have hs : univ.image f ⊆ removed U F := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,v,(mem_filter.mp v.property).2,Or.inr (hf v).1⟩
  calc
    _ = ∑ _i ∈ univ.image f, (1 : ℕ) := by simp [card_image_of_injective _ hinj]
    _ ≤ ∑ i ∈ univ.image f, (cap i - (kept m i).card) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      have he := (mem_filter.mp v.property).2
      have hempty : kept m (f v) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        intro u hu
        obtain ⟨hu',hfu⟩ := mem_kept.mp hu
        have heq := leaf_unique hcorner he (hf v).1 (mem_neigh.mp (hm.subset _ hu')).symm
        exact (hf v).2 (heq.symm ▸ hfu)
      rw [hempty,card_empty,(leaf hcorner he (mem_neigh.mpr (hf v).1)).1]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

end Poly.Trim
