import Gap.Split

/-!
# Tight triangles with three fractional entries

Two tight all-fractional triangles sharing a vertex must share an edge.
At the ends of this edge all other entries are zero. The two triangle
equations add up to the two degree equations there. Thus only a maximal
vertex-disjoint subfamily has to be counted for the dimension argument.
Each selected triangle requires one row but supplies at least three spare
fractional incidences. This rules out all such triangles.
-/

namespace Gap.Incidence

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z d : V → V → ℝ} {i j k a b : V}

structure Full (x z : V → V → ℝ) (i j k : V) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  li : deg x i < 3
  lj : deg x j < 3
  lk : deg x k < 3
  fij : Frac (z i j)
  fjk : Frac (z j k)
  fki : Frac (z k i)
  tight : z i j + z j k + z k i = 2

omit [Fintype V] in
private lemma add_rot (a b c : ℝ) : a + b + c = b + c + a := by ring

lemma Full.rot (h : Full x z i j k) : Full x z j k i :=
  ⟨h.jk, h.ij.symm, h.ik.symm, h.lj, h.lk, h.li, h.fjk, h.fki, h.fij,
    by rw [← add_rot, h.tight]⟩

lemma Full.swap (h : Full x z i j k) (hz : PenaltyOptimal x z) : Full x z i k j :=
  ⟨h.ik, h.ij, h.jk.symm, h.li, h.lk, h.lj, by rw [hz.symm]; exact h.fki,
    by rw [hz.symm]; exact h.fjk, by rw [hz.symm]; exact h.fij,
    by rw [hz.symm i k, hz.symm k j, hz.symm j i]; linarith only [h.tight]⟩

lemma Full.degree (h : Full x z i j k) (hz : PenaltyOptimal x z) : deg z i ≤ 2 :=
  hz.low_degree h.ij h.li h.lj h.fij.1

lemma Full.heavy (h : Full x z i j k) (hz : PenaltyOptimal x z) : 1 < z i j + z i k := by
  rw [hz.symm i k]
  linarith only [h.tight, h.fjk.2]

lemma Full.no_unit (h : Full x z i j k) (hz : PenaltyOptimal x z) (a : V) : z i a ≠ 1 := by
  intro ha
  have haj : a ≠ j := by rintro rfl; exact h.fij.2.ne ha
  have hak : a ≠ k := by rintro rfl; exact (h.swap hz).fij.2.ne ha
  have hsum := mass_le hz.toPenaltyFeasible i {a, j, k}
  rw [sum_insert (by simp [haj, hak]), sum_pair h.jk] at hsum
  linarith only [hsum, ha, h.heavy hz, h.degree hz]

lemma Full.no_pairs (h : Full x z i j k) (hz : PenaltyOptimal x z) : pairs x z i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  have hj : j ∉ s := by
    intro hjs
    obtain ⟨a, _, _, _, _, _, _, ha⟩ := pair_at hz hs hjs
    exact h.rot.no_unit hz a ha
  have hk : k ∉ s := by
    intro hks
    obtain ⟨a, _, _, _, _, _, _, ha⟩ := pair_at hz hs hks
    exact h.rot.rot.no_unit hz a ha
  have hsum := mass_le hz.toPenaltyFeasible i (insert j (insert k s))
  rw [sum_insert (by simp [h.jk, hj]), sum_insert hk, pair_mass hs] at hsum
  linarith only [hsum, h.heavy hz, h.degree hz]

lemma Full.spare (h : Full x z i j k) (hz : PenaltyOptimal x z) :
    2 * (rows x z i).card < (fracRow z i).card := by
  by_contra! hh
  have he := le_antisymm (row_cap hz i) hh
  obtain ⟨hc, hm⟩ := row_complete hz he
  have hp : (fracRow z i).Nonempty := ⟨j, mem_fracRow.mpr h.fij⟩
  have hr : rows x z i = {fracRow z i} := by
    unfold rows
    rw [h.no_pairs hz]
    split
    · simp [rest, h.no_pairs hz]
    · simp_all [rows, h.no_pairs hz]
  have hsum := (hm (fracRow z i) (by simp [hr])).2
  have hsub : ({j,k} : Finset V) ⊆ fracRow z i := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_fracRow.mpr h.fij
    · rw [mem_singleton.mp ha]
      exact mem_fracRow.mpr (h.swap hz).fij
  have hl := sum_le_sum_of_subset_of_nonneg (f := z i) hsub (fun a _ _ => hz.nonneg i a)
  rw [sum_pair h.jk] at hl
  linarith only [hl, hsum, h.heavy hz]

private lemma saturated (hz : PenaltyOptimal x z) (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (hr : ∀ i, (deg z i = 2 ∨ deg z i = 3) → deg d i = 0)
    {s : Finset V} (hs : ∑ j ∈ s, z i j = 2) (hi : deg z i ≤ 2) :
    ∑ j ∈ s, d i j = 0 := by
  have hi' := le_antisymm hi (hs ▸ mass_le hz.toPenaltyFeasible i s)
  rw [sum_subset (subset_univ s) (f := d i) ?_]
  · exact hr i (.inl hi')
  intro j _ hj
  exact hf i j fun h => by
    have ht := mass_lt hz.toPenaltyFeasible hj h.1
    linarith

lemma Full.transfer_edge (h : Full x z i j k) (h' : Full x z i j a) (hz : PenaltyOptimal x z)
    (hd : ∀ i j, d i j = d j i) (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (hr : ∀ i, (deg z i = 2 ∨ deg z i = 3) → deg d i = 0)
    (he : d i j + d j a + d a i = 0) : d i j + d j k + d k i = 0 := by
  by_cases ha : k = a
  · rwa [ha]
  have h1 := mass_le hz.toPenaltyFeasible i {j, k, a}
  have h2 := mass_le hz.toPenaltyFeasible j {i, k, a}
  have hj : j ∉ ({k,a} : Finset V) := by simp [h.jk, h'.jk]
  have hi : i ∉ ({k,a} : Finset V) := by simp [h.ik, h'.ik]
  have heq : (∑ l ∈ ({j,k,a} : Finset V), z i l) + ∑ l ∈ ({i,k,a} : Finset V), z j l = 4 := by
    rw [sum_insert hj, sum_pair ha, sum_insert hi, sum_pair ha]
    linarith only [h.tight, h'.tight, hz.symm i k, hz.symm i a, hz.symm i j]
  have hi' := saturated hz hf hr (s := {j,k,a})
    (by linarith only [heq, h1, h2, h.degree hz, h.rot.degree hz]) (h.degree hz)
  have hj' := saturated hz hf hr (s := {i,k,a})
    (by linarith only [heq, h1, h2, h.degree hz, h.rot.degree hz]) (h.rot.degree hz)
  rw [sum_insert hj, sum_pair ha] at hi'
  rw [sum_insert hi, sum_pair ha] at hj'
  linarith only [hi', hj', he, hd i j, hd i k, hd i a]

lemma Full.transfer (h : Full x z i j k) (h' : Full x z i a b) (hz : PenaltyOptimal x z)
    (hd : ∀ i j, d i j = d j i) (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (hr : ∀ i, (deg z i = 2 ∨ deg z i = 3) → deg d i = 0)
    (he : d i a + d a b + d b i = 0) : d i j + d j k + d k i = 0 := by
  have he' : d i b + d b a + d a i = 0 := by
    linarith only [he, hd i a, hd i b, hd a b]
  by_cases hja : j = a
  · subst a; exact h.transfer_edge h' hz hd hf hr he
  by_cases hjb : j = b
  · subst b; exact h.transfer_edge (h'.swap hz) hz hd hf hr he'
  by_cases hka : k = a
  · subst a
    have ht := (h.swap hz).transfer_edge h' hz hd hf hr he
    linarith only [ht, hd i j, hd i k, hd j k]
  by_cases hkb : k = b
  · subst b
    have ht := (h.swap hz).transfer_edge (h'.swap hz) hz hd hf hr he'
    linarith only [ht, hd i j, hd i k, hd j k]
  have hs := mass_le hz.toPenaltyFeasible i {j,k,a,b}
  rw [sum_insert (by simp [h.jk,hja,hjb]), sum_insert (by simp [hka,hkb]),
    sum_pair h'.jk] at hs
  linarith only [hs, h.degree hz, h.heavy hz, h'.heavy hz]

private lemma base_zero (hz : PenaltyOptimal x z) (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (ht : z i j + z j k + z k i = 2) (h : z j k = 0) : d i j + d j k + d k i = 0 := by
  have hij : z i j = 1 := by linarith only [ht, h, hz.capped i j, hz.capped k i]
  have hki : z k i = 1 := by linarith only [ht, h, hz.capped i j, hz.capped k i]
  simp [hf i j (by simp [Frac, hij]), hf j k (by simp [Frac, h]), hf k i (by simp [Frac, hki])]

private lemma base_unit (hz : PenaltyOptimal x z) (hd : ∀ i j, d i j = d j i)
    (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (hr : ∀ i, ∀ s ∈ rows x z i, ∑ j ∈ s, d i j = 0)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (li : deg x i < 3) (lj : deg x j < 3) (lk : deg x k < 3)
    (ht : z i j + z j k + z k i = 2) (h : z j k = 1)
    (hij : Frac (z i j)) (hki : Frac (z k i)) :
    d i j + d j k + d k i = 0 := by
  have hp : ({j,k} : Finset V) ∈ pairs x z i := mem_filter.mpr
    ⟨mem_univ _, j, k, rfl, ij, ik, jk, li, lj, lk, hij, by rw [hz.symm]; exact hki,
      h, by rw [hz.symm i k]; linarith only [ht, h]⟩
  have hs := hr i _ (pairs_rows x z i hp)
  rw [sum_pair jk] at hs
  rw [hd k i, hf j k (by simp [Frac, h])]
  linarith only [hs]

lemma direction_of_full (hz : PenaltyOptimal x z) (hd : ∀ i j, d i j = d j i)
    (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (hr : ∀ i, ∀ s ∈ rows x z i, ∑ j ∈ s, d i j = 0)
    (hfull : ∀ i j k, Full x z i j k → d i j + d j k + d k i = 0) : ActiveDirection x z d := by
  refine ⟨hd, hf, degree_rows hz hf hr, ?_⟩
  intro i j k ij ik jk li lj lk ht
  have ht' : z j k + z k i + z i j = 2 := by linarith
  have ht'' : z k i + z i j + z j k = 2 := by linarith
  by_cases hij : z i j = 0
  · rw [← add_rot]; exact base_zero hz hf ht'' hij
  by_cases hjk : z j k = 0
  · exact base_zero hz hf ht hjk
  by_cases hki : z k i = 0
  · rw [add_rot]; exact base_zero hz hf ht' hki
  have pij := lt_of_le_of_ne (hz.nonneg i j) (Ne.symm hij)
  have pjk := lt_of_le_of_ne (hz.nonneg j k) (Ne.symm hjk)
  have pki := lt_of_le_of_ne (hz.nonneg k i) (Ne.symm hki)
  rcases (hz.capped i j).eq_or_lt with u | f
  · rw [← add_rot]
    exact base_unit hz hd hf hr ik.symm jk.symm ij lk li lj ht'' u
      ⟨pki, by linarith⟩ ⟨pjk, by linarith⟩
  rcases (hz.capped j k).eq_or_lt with v | g
  · exact base_unit hz hd hf hr ij ik jk li lj lk ht v ⟨pij, f⟩ ⟨pki, by linarith⟩
  rcases (hz.capped k i).eq_or_lt with w | h
  · rw [add_rot]
    exact base_unit hz hd hf hr jk ij.symm ik.symm lj lk li ht' w ⟨pjk, g⟩ ⟨pij, f⟩
  exact hfull i j k ⟨ij, ik, jk, li, lj, lk, ⟨pij,f⟩, ⟨pjk,g⟩, ⟨pki,h⟩, ht⟩

private def verts (t : V × V × V) : Finset V := {t.1, t.2.1, t.2.2}

private def value (d : V → V → ℝ) (t : V × V × V) := d t.1 t.2.1 + d t.2.1 t.2.2 + d t.2.2 t.1

private def valid (x z : V → V → ℝ) (t : V × V × V) := Full x z t.1 t.2.1 t.2.2

private lemma rotate {t : V × V × V} (h : valid x z t) (hi : i ∈ verts t) :
    ∃ j k, Full x z i j k ∧ ∀ d, value d t = d i j + d j k + d k i := by
  rcases t with ⟨a,b,c⟩
  change Full x z a b c at h
  simp only [verts, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨b,c,h,fun _ => rfl⟩
  · exact ⟨c,a,h.rot,fun d => add_rot _ _ _⟩
  · exact ⟨a,b,h.rot.rot,fun d => (add_rot _ _ _).symm⟩

private lemma pack (x z : V → V → ℝ) :
    ∃ S : Finset (V × V × V), (∀ t ∈ S, valid x z t) ∧
      (↑S : Set (V × V × V)).PairwiseDisjoint verts ∧
      ∀ t, valid x z t → ∃ u ∈ S, ¬ Disjoint (verts t) (verts u) := by
  let F := (univ : Finset (Finset (V × V × V))).filter fun (S : Finset (V × V × V)) =>
    (∀ t ∈ S, valid x z t) ∧ (↑S : Set (V × V × V)).PairwiseDisjoint verts
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F Finset.card hF
  obtain ⟨hvalid, hdis⟩ := (mem_filter.mp hS).2
  refine ⟨S, hvalid, hdis, ?_⟩
  intro t ht
  by_contra! h
  have hnot : t ∉ S := by
    intro hmem
    exact disjoint_left.mp (h t hmem) (show t.1 ∈ verts t by simp [verts]) (by simp [verts])
  have hmem : insert t S ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ht
      · exact hvalid u hu
    · rw [coe_insert]
      exact hdis.insert (fun u hu _ => h u hu)
  have hle := hmax (insert t S) hmem
  rw [card_insert_of_notMem hnot] at hle
  omega

/-- Every incidence slot is occupied, so no tight all-fractional triangle
can remain. -/
theorem all_slots (hz : PenaltyOptimal x z) (h0 : ∀ i, z i i = 0) :
    ∀ i, 2 * (rows x z i).card = (fracRow z i).card := by
  obtain ⟨S, hvalid, hdis, hmax⟩ := pack x z
  have hb := rank_split hz.symm h0 (rows x z) (fun t : ↥S => t.val) (by
    intro d hd hf hr ht
    apply hz.rigid
    refine direction_of_full hz hd hf hr ?_
    intro i j k hij
    obtain ⟨u, hu, ho⟩ := hmax (i,j,k) hij
    obtain ⟨a, hat, hau⟩ := not_disjoint_iff.mp ho
    obtain ⟨p,q,h1,hd1⟩ := rotate (t := (i,j,k)) (x := x) (z := z) hij hat
    obtain ⟨r,s,h2,hd2⟩ := rotate (hvalid u hu) hau
    change value d (i,j,k) = 0
    rw [hd1]
    apply h1.transfer h2 hz hd hf (degree_rows hz hf hr)
    rw [← hd2]
    exact ht ⟨u, hu⟩)
  rw [Fintype.card_coe] at hb
  let U := S.biUnion verts
  have hU : U.card = 3 * S.card := by
    unfold U
    rw [card_biUnion hdis]
    calc
      _ = ∑ _t ∈ S, 3 := by
        refine sum_congr rfl fun t ht => ?_
        have h := hvalid t ht
        simp [verts, h.ij, h.ik, h.jk]
      _ = _ := by simp [Nat.mul_comm]
  have hsum : (∑ i, (2 * (rows x z i).card + if i ∈ U then 1 else 0)) ≤
      ∑ i, (fracRow z i).card := by
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      obtain ⟨t, ht, hit⟩ := mem_biUnion.mp hi
      obtain ⟨j,k,h,_⟩ := rotate (hvalid t ht) hit
      exact h.spare hz
    · simpa using row_cap hz i
  rw [sum_add_distrib, ← Finset.mul_sum, ← card_filter] at hsum
  have hfilt : univ.filter (fun i => i ∈ U) = U := by ext; simp
  rw [hfilt, hU] at hsum
  have htot : (∑ i, 2 * (rows x z i).card) = ∑ i, (fracRow z i).card := by
    rw [← Finset.mul_sum]
    omega
  exact fun i => (sum_eq_sum_iff_of_le (fun i _ => row_cap hz i)).mp htot i (mem_univ _)

theorem no_full (hz : PenaltyOptimal x z) (h0 : ∀ i, z i i = 0) :
    ∀ i j k, ¬ Full x z i j k := fun i _ _ h => (h.spare hz).ne (all_slots hz h0 i)

end
end Gap.Incidence
