import Gap.Alternation

/-!
# Preserving triangles during alternation

An edge of a constrained pair has a neighbor with a unit incidence,
so that neighbor cannot itself be split. It follows that a triangle of
three half-edges always has two edges in a common row. If one corner
is split, there is such a row at one of the other corners.
-/

namespace Gap.Incidence

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z d : V → V → ℝ} {c a b s t i j k : V}

def interim (z d : V → V → ℝ) (i j : V) := z i j + d i j / 2

lemma Shift.sym (hd : Shift x z c d) (hz : HalfOptimal x z) (i j : V) :
    interim z d i j = interim z d j i := by
  simp only [interim,hz.symm i j,hd.symm i j]

lemma Shift.bounds (hd : Shift x z c d) (hz : HalfOptimal x z) (i j : V) :
    0 ≤ interim z d i j ∧ interim z d i j ≤ 1 := by
  unfold interim
  by_cases h : Frac (z i j)
  · obtain ⟨hl,hu⟩ := abs_le.mp (hd.bound i j)
    rw [hz.half i j h]
    constructor <;> linarith
  · rw [hd.fixed i j h, zero_div, add_zero]
    exact ⟨hz.nonneg i j,hz.capped i j⟩

lemma Shift.zero (hd : Shift x z c d) (h : z i j = 0) : interim z d i j = 0 := by
  simp [interim, hd.fixed i j (by simp [Frac,h]), h]

lemma Shift.unit (hd : Shift x z c d) (h : z i j = 1) : interim z d i j = 1 := by
  simp [interim, hd.fixed i j (by simp [Frac,h]), h]

lemma Shift.degree (hd : Shift x z c d) (hz : HalfOptimal x z) (hi : i ≠ c) :
    deg (interim z d) i = deg z i := by
  have hdeg : deg d i = 0 := by
    rw [restrict_row hd.fixed, ← (hz.paired i).1, sum_biUnion (row_disjoint hz.toPenaltyOptimal i)]
    refine sum_eq_zero fun u hu => ?_
    obtain ⟨j,k,hjk,rfl⟩ := card_eq_two.mp (((hz.paired i).2 u hu).1)
    rw [id_eq,sum_pair hjk]
    exact hd.pair i hi j k hjk hu
  unfold deg at hdeg ⊢
  simp only [interim, sum_add_distrib, ← Finset.sum_div, hdeg, zero_div, add_zero]

lemma Shift.common (hd : Shift x z c d) (hz : HalfOptimal x z) (hi : i ≠ c)
    (hjk : j ≠ k) (hp : ({j,k} : Finset V) ∈ rows x z i) :
    interim z d i j + interim z d i k = 1 := by
  have hm := ((hz.paired i).2 _ hp).2
  rw [sum_pair hjk] at hm
  unfold interim
  linarith only [hm, hd.pair i hi j k hjk hp]

lemma Site.split (h : Site x z c a b s t) : (rows x z c).card = 2 := by
  have hne : ({a,b} : Finset V) ≠ {s,t} := fun e => by
    have hm : a ∈ ({s,t} : Finset V) := e ▸ (show a ∈ ({a,b} : Finset V) by simp)
    simp [h.as',h.at'] at hm
  simp [h.eq,hne]

lemma Site.fracs (h : Site x z c a b s t) :
    Frac (z c a) ∧ Frac (z c b) ∧ Frac (z c s) ∧ Frac (z c t) := by
  simp only [← mem_fracRow, h.four]
  simp

lemma Site.distinct (h : Site x z c a b s t) (hz : HalfOptimal x z) :
    c ≠ a ∧ c ≠ b ∧ c ≠ s ∧ c ≠ t := by
  have hn : c ∉ fracRow z c := by simp [hz.diagonal, Frac]
  rw [h.four] at hn
  simpa using hn

lemma split_no_unit (hz : HalfOptimal x z) (hi : (rows x z i).card = 2) (j : V) :
    z i j ≠ 1 := by
  have hm := frac_mass hz.toPenaltyFeasible i
  rw [← (hz.paired i).1, sum_biUnion (row_disjoint hz.toPenaltyOptimal i)] at hm
  have he : ∑ s ∈ rows x z i, ∑ a ∈ id s, z i a = 2 := by
    calc
      _ = ∑ _s ∈ rows x z i, (1 : ℝ) :=
        sum_congr rfl fun s hs => ((hz.paired i).2 s hs).2
      _ = _ := by simp [hi]
  intro h
  have hpos : 0 < ((units z i).card : ℝ) := by
    exact_mod_cast (card_pos.mpr (show (units z i).Nonempty from
      ⟨j,by simp [units,h]⟩))
  linarith only [hpos, hm, he, (hz.split i hi).2]

private lemma unsplit_pair (hz : HalfOptimal x z) (hjk : j ≠ k)
    (hj : Frac (z i j)) (hk : Frac (z i k)) (hi : (rows x z i).card ≠ 2) :
    ({j,k} : Finset V) ∈ rows x z i := by
  obtain ⟨r,hr,hjr⟩ := mem_biUnion.mp ((hz.paired i).1.symm ▸ mem_fracRow.mpr hj)
  obtain ⟨q,hq,hkq⟩ := mem_biUnion.mp ((hz.paired i).1.symm ▸ mem_fracRow.mpr hk)
  have hone := hz.atMostTwo i
  have heq := card_le_one.mp (show (rows x z i).card ≤ 1 by omega) r hr q hq
  subst q
  have hsub : ({j,k} : Finset V) ⊆ r := insert_subset hjr (singleton_subset_iff.mpr hkq)
  have he := eq_of_subset_of_card_le hsub (by rw [((hz.paired i).2 _ hr).1]; simp [hjk])
  rwa [he]

private lemma split_pair (hz : HalfOptimal x z) (hjk : j ≠ k)
    (hj : Frac (z i j)) (hk : Frac (z i k))
    (hsj : (rows x z j).card = 2) (hsk : (rows x z k).card = 2) :
    ({j,k} : Finset V) ∈ rows x z i := by
  by_cases hi : (rows x z i).card = 2
  · obtain ⟨a,b,s,t,h⟩ := site_of_split hz hi
    have hmem (l : V) (hl : Frac (z i l)) (hsl : (rows x z l).card = 2) :
        l ∈ ({s,t} : Finset V) := by
      have h1 := mem_fracRow.mpr hl
      rw [← (hz.paired i).1] at h1
      obtain ⟨r,hr,hlr⟩ := mem_biUnion.mp h1
      rw [h.eq,mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl
      · obtain ⟨u,_,_,_,_,_,_,hu⟩ := pair_at hz.toPenaltyOptimal h.first hlr
        exact (split_no_unit hz hsl u hu).elim
      · exact hlr
    have hsub : ({j,k} : Finset V) ⊆ {s,t} := insert_subset (hmem j hj hsj) (singleton_subset_iff.mpr (hmem k hk hsk))
    have he := eq_of_subset_of_card_le hsub (by simp [h.st,hjk])
    rw [he,h.eq]
    simp
  · exact unsplit_pair hz hjk hj hk hi

lemma Shift.hinge (hd : Shift x z c d) (hz : HalfOptimal x z)
    (hi : i ≠ c) (hj : j ≠ c) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (fij : Frac (z i j)) (fjk : Frac (z j k)) (fki : Frac (z k i))
    (hk : k ≠ c ∨ (rows x z k).card = 2) :
    interim z d i j + interim z d j k + interim z d k i ≤ 2 := by
  have fik : Frac (z i k) := by rw [hz.symm]; exact fki
  have fji : Frac (z j i) := by rw [hz.symm]; exact fij
  have fkj : Frac (z k j) := by rw [hz.symm]; exact fjk
  by_cases hsj : (rows x z j).card = 2
  · by_cases hsk : (rows x z k).card = 2
    · have he := hd.common hz hi hjk (split_pair hz hjk fij fik hsj hsk)
      linarith only [he,hd.sym hz k i,(hd.bounds hz j k).2]
    · have he := hd.common hz (hk.resolve_right hsk) hij (unsplit_pair hz hij fki fkj hsk)
      linarith only [he,hd.sym hz k j,(hd.bounds hz i j).2]
  · have he := hd.common hz hj hik (unsplit_pair hz hik fji fjk hsj)
    linarith only [he,hd.sym hz j i,(hd.bounds hz k i).2]

lemma Shift.triangle (hd : Shift x z c d) (hz : HalfOptimal x z)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (li : deg x i < 3) (lj : deg x j < 3) (lk : deg x k < 3)
    (hi : i ≠ c) (hj : j ≠ c) (hk : k ≠ c ∨ (rows x z k).card = 2)
    (hex : k = c → ∀ u ∈ pairs x z c, ∑ l ∈ u, interim z d c l ≤ 1) :
    interim z d i j + interim z d j k + interim z d k i ≤ 2 := by
  by_cases h1 : z i j = 0
  · linarith only [hd.zero h1,(hd.bounds hz j k).2,(hd.bounds hz k i).2]
  by_cases h2 : z j k = 0
  · linarith only [hd.zero h2,(hd.bounds hz i j).2,(hd.bounds hz k i).2]
  by_cases h3 : z k i = 0
  · linarith only [hd.zero h3,(hd.bounds hz i j).2,(hd.bounds hz j k).2]
  have hi' := (hz.entries i j).resolve_left h1
  have hj' := (hz.entries j k).resolve_left h2
  have hk' := (hz.entries k i).resolve_left h3
  have ht := hz.tri i j k hij hik hjk li lj lk
  rcases hi' with a | a
  · rcases hj' with b | b
    · rcases hk' with f | f
      · exact hd.hinge hz hi hj hij hik hjk (by norm_num [Frac,a]) (by norm_num [Frac,b])
          (by norm_num [Frac,f]) hk
      · have hb : z j i = 1/2 := by rw [hz.symm,a]
        have hp : ({k,i} : Finset V) ∈ pairs x z j := mem_filter.mpr
          ⟨mem_univ _,k,i,rfl,hjk,hij.symm,hik.symm,lj,lk,li,
            by norm_num [Frac,b], by norm_num [Frac,hb],f,by linarith⟩
        have he := hd.common hz hj hik.symm (pairs_rows x z j hp)
        linarith only [he,hd.sym hz j i,(hd.bounds hz k i).2]
    · have hki : z k i = 1/2 := hk'.resolve_right (by intro h; linarith)
      have hik' : z i k = 1/2 := by rw [hz.symm,hki]
      have hp : ({j,k} : Finset V) ∈ pairs x z i := mem_filter.mpr
        ⟨mem_univ _,j,k,rfl,hij,hik,hjk,li,lj,lk,
          by norm_num [Frac,a], by norm_num [Frac,hik'],b,by linarith⟩
      have he := hd.common hz hi hjk (pairs_rows x z i hp)
      linarith only [he,hd.sym hz i k,(hd.bounds hz j k).2]
  · have b : z j k = 1/2 := hj'.resolve_right (by intro h; rcases hk' with f|f <;> linarith)
    have f : z k i = 1/2 := hk'.resolve_right (by intro h; linarith)
    have hkj : z k j = 1/2 := by rw [hz.symm,b]
    have hp : ({i,j} : Finset V) ∈ pairs x z k := mem_filter.mpr
      ⟨mem_univ _,i,j,rfl,hik.symm,hjk.symm,hij,lk,li,lj,
        by norm_num [Frac,f], by norm_num [Frac,hkj],a,by linarith⟩
    have he : interim z d k i + interim z d k j ≤ 1 := by
      by_cases hkc : k = c
      · subst k
        have he := hex rfl _ hp
        rwa [sum_pair hij] at he
      · exact (hd.common hz hkc hij (pairs_rows x z k hp)).le
    linarith only [he,hd.sym hz k j,(hd.bounds hz i j).2]

end
end Gap.Incidence
