import Gap.Edit

/-!
# Eliminating vertices with two pairs

Use a small alternating change when the second pair has no constrained
base. Otherwise reroute the entire second base for separate arcs, or
half the first base for crossing arcs. In each case a positive entry
vanishes while degrees and triangle feasibility are preserved.
-/

namespace Gap.Incidence

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z d : V → V → ℝ} {c a b s t i j : V}

def constrained (x z : V → V → ℝ) (s t : V) : Prop :=
  deg x s < 3 ∧ deg x t < 3 ∧ z s t = 1

lemma Site.only_first (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (hu : ¬ constrained x z s t) {u : Finset V} (hp : u ∈ pairs x z c) : u = {a,b} := by
  have hr := pairs_rows x z c hp
  rw [h.eq, mem_insert, mem_singleton] at hr
  rcases hr with he | rfl
  · exact he
  · obtain ⟨p,q,he,_,_,hpq,_,lp,lq,_,_,h1,_⟩ := (mem_filter.mp hp).2
    have hs : s ∈ ({p,q} : Finset V) := he ▸ (show s ∈ ({s,t} : Finset V) by simp)
    have ht : t ∈ ({p,q} : Finset V) := he ▸ (show t ∈ ({s,t} : Finset V) by simp)
    simp only [mem_insert,mem_singleton] at hs ht
    have hst := h.st
    have heither : (s = p ∧ t = q) ∨ (s = q ∧ t = p) := by grind
    exfalso
    apply hu
    rcases heither with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨lp,lq,h1⟩
    · exact ⟨lq,lp,by rw [hz.symm]; exact h1⟩

lemma Site.plain (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (hu : ¬ constrained x z s t) (hd : Shift x z c d)
    (ha : d c a = -1) (hbal : d c a + d c b + d c s + d c t = 0) : False := by
  have hy : interim z d c a = 0 := by
    unfold interim
    rw [ha,hz.half _ _ h.fracs.1]
    norm_num
  refine reject hz hd (hd.sym hz) (hd.bounds hz) (fun _ _ he => hd.zero he)
    ?_ (fun _ _ _ _ => le_rfl) ?_ ⟨a,h.fracs.1.1,hy⟩
  · intro i
    by_cases hi : i = c
    · subst i; rw [h.balance hd,hbal]; ring
    · exact hd.degree hz hi
  · intro i j hi hj hij li lj lc
    have he := hd.triangle hz hij hi hj li lj lc hi hj (.inr h.split) (by
      intro _ u hp
      rw [h.only_first hz hu hp,sum_pair h.ab,hy,zero_add]
      exact (hd.bounds hz c b).2)
    linarith only [he,hd.sym hz j c]

lemma Site.parallel_unit (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (hu : constrained x z s t) (hd : Shift x z c d)
    (ha : d c a = -1) (hb : d c b = -1) (hs : d c s = -1) (ht : d c t = -1) : False := by
  obtain ⟨fa,fb,fs,ft⟩ := h.fracs
  obtain ⟨_,_,cs,ct⟩ := h.distinct hz
  have hzero (i : V) : interim z d c i = 0 := by
    by_cases hia : i = a
    · subst i; norm_num [interim,ha,hz.half _ _ fa]
    by_cases hib : i = b
    · subst i; norm_num [interim,hb,hz.half _ _ fb]
    by_cases his : i = s
    · subst i; norm_num [interim,hs,hz.half _ _ fs]
    by_cases hit : i = t
    · subst i; norm_num [interim,ht,hz.half _ _ ft]
    exact hd.zero (h.outside hz hia hib his hit)
  refine h.reject_patch hz hd (r := 1) h.st fs ft (hzero _) (hzero _) hu.2.2
    (by norm_num) le_rfl (by linarith) ?_ ⟨a,fa.1,?_⟩
  · intro i j hi hj hij _ _ _
    rw [patch_center _ cs ct, patch_center _ cs ct, patch_off _ h.st hi hj, hzero i,hzero j]
    have h1 := (hd.bounds hz i j).2
    have hst := h.st
    split_ifs <;> grind
  · rw [patch_center _ cs ct, hzero]
    simp [h.as',h.at']

private lemma saturated_site (hz : HalfOptimal x z) (hd : Shift x z c d)
    (hcs : c ≠ s) (hct : c ≠ t) (hs : deg z s ≤ 2)
    (hsc : interim z d s c = 1) (hst : interim z d s t = 1) (hic : i ≠ c) (hit : i ≠ t) :
    interim z d s i ≤ 0 := by
  by_contra! hp
  have hh := sum_lt_sum_of_subset (f := interim z d s) (subset_univ ({c,t} : Finset V))
    (mem_univ i) (by simp [hic,hit]) hp (fun j _ _ => (hd.bounds hz s j).1)
  rw [sum_pair hct,hsc,hst] at hh
  exact (not_lt.mpr ((hd.degree hz hcs.symm).le.trans hs)) (by norm_num at hh; exact hh)

lemma Site.cross_unit (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (hu : constrained x z s t) (hd : Shift x z c d)
    (ha : d c a = -1) (hb : d c b = -1) (hs : d c s = 1) (ht : d c t = -1) : False := by
  obtain ⟨fa,fb,fs,ft⟩ := h.fracs
  obtain ⟨ca,cb,cs,ct⟩ := h.distinct hz
  let y := interim z d
  let w := patch y c a b (1/2)
  have hya : y c a = 0 := by norm_num [y,interim,ha,hz.half _ _ fa]
  have hyb : y c b = 0 := by norm_num [y,interim,hb,hz.half _ _ fb]
  have hys : y c s = 1 := by norm_num [y,interim,hs,hz.half _ _ fs]
  have hyt : y c t = 0 := by norm_num [y,interim,ht,hz.half _ _ ft]
  have hws : w c s = 1 := by
    unfold w
    rw [patch_center _ ca cb, hys]
    simp [h.as'.symm,h.bs.symm]
  have hwt : w c t = 0 := by
    unfold w
    rw [patch_center _ ca cb, hyt]
    simp [h.at'.symm,h.bt.symm]
  have hsmall (i : V) (hi : i ≠ s) : w c i ≤ 1/2 := by
    unfold w
    rw [patch_center _ ca cb]
    by_cases hia : i = a
    · subst i; simp [hya,h.ab]
    by_cases hib : i = b
    · subst i; simp [hyb,h.ab.symm]
    by_cases hit : i = t
    · subst i; norm_num [hyt,h.at'.symm,h.bt.symm]
    have hz' : y c i = 0 := hd.zero (h.outside hz hia hib hi hit)
    norm_num [hz',hia,hib]
  have hoff (i j : V) (hi : i ≠ c) (hj : j ≠ c) : w i j ≤ y i j := by
    unfold w
    rw [patch_off _ h.ab hi hj]
    split <;> linarith
  have hsat (i : V) (hic : i ≠ c) (hit : i ≠ t) (lc : deg x c < 3) : y s i ≤ 0 := by
    have hs' := hz.low_degree cs.symm hu.1 lc (by rw [hz.symm]; exact fs.1)
    exact saturated_site hz hd cs ct hs' (by rw [hd.sym hz]; exact hys) (hd.unit hu.2.2) hic hit
  refine h.reject_patch hz hd (r := 1/2) h.ab fa fb hya hyb (h.base hz)
    (by norm_num) (by norm_num) (by linarith) ?_ ⟨t,ft.1,hwt⟩
  intro i j hi hj hij _ _ lc
  change w c i + w i j + w c j ≤ 2
  have hw : w i j ≤ 1 := (hoff i j hi hj).trans (hd.bounds hz i j).2
  by_cases his : i = s
  · subst i
    by_cases hjt : j = t
    · subst j; linarith only [hws,hwt,hw]
    · linarith only [hws,hoff s j hi hj,hsat j hj hjt lc,hsmall j hij.symm]
  by_cases hjs : j = s
  · subst j
    by_cases hit : i = t
    · subst i; linarith only [hws,hwt,hw]
    · have hsym : y i s = y s i := hd.sym hz i s
      linarith only [hws,hoff i s hi hj,hsym,hsat i hi hit lc,hsmall i his]
  linarith only [hw,hsmall i his,hsmall j hjs]

lemma no_split (hz : HalfOptimal x z) (c : V) : (rows x z c).card ≤ 1 := by
  by_contra! h
  have he : (rows x z c).card = 2 := by have := hz.atMostTwo c; omega
  obtain ⟨a,b,s,t,hsite,hm⟩ := alternating hz he
  by_cases hu : constrained x z s t
  · rcases hm with hm | hm
    · obtain ⟨d,hd,ha,hb,hs,ht⟩ := hm (-1) (by norm_num)
      exact hsite.parallel_unit hz hu hd ha hb hs ht
    · obtain ⟨d,hd,ha,hb,hs,ht⟩ := hm (-1) (by norm_num)
      exact hsite.cross_unit hz hu hd ha hb hs ht
  · rcases hm with hm | hm
    · obtain ⟨d,hd,ha,hb,hs,ht⟩ := hm 1 (by norm_num)
      exact hsite.plain hz hu hd ha (by linarith)
    · obtain ⟨d,hd,ha,hb,hs,ht⟩ := hm 0 (by norm_num)
      exact hsite.plain hz hu hd ha (by linarith)

end
end Gap.Incidence

namespace Gap

open Incidence
variable {V : Type} [Fintype V] {x z : V → V → ℝ}

/-- No splitting is necessary. Every vertex has zero or two half-edges. -/
theorem HalfOptimal.frac_degree (hz : HalfOptimal x z) (i : V) :
    (fracRow z i).card = 0 ∨ (fracRow z i).card = 2 := by
  have := no_split hz i
  have he := all_slots hz.toPenaltyOptimal hz.diagonal i
  omega

end Gap
