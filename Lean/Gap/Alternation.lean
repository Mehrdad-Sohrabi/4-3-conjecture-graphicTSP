import Gap.Arcs

/-!
# The two possible alternating patterns at a split

One constrained pair is called ab, the other pair st. The two arcs can
join ab and st separately or cross between them. In the crossing case
exactly one arc has opposite signs at its ends by rigidity.
-/

namespace Gap.Incidence

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z d e : V → V → ℝ} {c a b s t : V}

structure Site (x z : V → V → ℝ) (c a b s t : V) : Prop where
  ab : a ≠ b
  as' : a ≠ s
  at' : a ≠ t
  bs : b ≠ s
  bt : b ≠ t
  st : s ≠ t
  first : ({a,b} : Finset V) ∈ pairs x z c
  eq : rows x z c = {{a,b},{s,t}}
  four : fracRow z c = {a,b,s,t}

lemma site_of_split (hz : HalfOptimal x z) (hs : (rows x z c).card = 2) :
    ∃ a b s t, Site x z c a b s t := by
  obtain ⟨p,hp⟩ := (hz.split c hs).1
  have hp' := pairs_rows x z c hp
  have hq : (rows x z c \ {p}).card = 1 := by
    rw [sdiff_singleton_eq_erase, card_erase_of_mem hp', hs]
  obtain ⟨q,he⟩ := card_eq_one.mp hq
  have heq : rows x z c = {p,q} := by
    rw [← he, sdiff_singleton_eq_erase, insert_erase hp']
  have hq' : q ∈ rows x z c := by rw [heq]; simp
  have hpq : p ≠ q := by intro e; rw [e] at heq; simp [heq] at hs
  have hdis : Disjoint p q := row_disjoint hz.toPenaltyOptimal c hp' hq' hpq
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (pair_card hp)
  obtain ⟨s,t,hst,rfl⟩ := card_eq_two.mp (((hz.paired c).2 q hq').1)
  simp [disjoint_left] at hdis
  refine ⟨a,b,s,t,hab,by grind,by grind,by grind,by grind,hst,hp,heq,?_⟩
  rw [← (hz.paired c).1, heq]
  ext i
  simp; tauto

lemma Site.swapQ (h : Site x z c a b s t) : Site x z c a b t s :=
  ⟨h.ab,h.at',h.as',h.bt,h.bs,h.st.symm,h.first,
    by rw [pair_comm t s]; exact h.eq,
    by rw [pair_comm t s]; exact h.four⟩

lemma Site.swapBoth (h : Site x z c a b s t) : Site x z c b a t s :=
  ⟨h.ab.symm,h.bt,h.bs,h.at',h.as',h.st.symm,
    by rw [pair_comm b a]; exact h.first,
    by rw [pair_comm b a, pair_comm t s]; exact h.eq,
    by rw [insert_comm b a, pair_comm t s]; exact h.four⟩

lemma Site.rigid (h : Site x z c a b s t) (hz : HalfOptimal x z) (hd : Flow x z c d)
    (hab : d c a + d c b = 0) (hst : d c s + d c t = 0) : d = 0 := by
  apply hz.pair_rigid hd.symm hd.fixed
  intro i u hu
  by_cases hi : i = c
  · subst i
    rw [h.eq, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · rw [sum_pair h.ab]; exact hab
    · rw [sum_pair h.st]; exact hst
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (((hz.paired i).2 u hu).1)
    rw [sum_pair hab]
    exact hd.pair i hi a b hab hu

structure Shift (x z : V → V → ℝ) (c : V) (d : V → V → ℝ) : Prop extends Flow x z c d where
  bound : ∀ i j, |d i j| ≤ 1

def Modes (x z : V → V → ℝ) (c a b s t : V) : Prop :=
  (∀ q : ℝ, |q| ≤ 1 → ∃ d, Shift x z c d ∧
    d c a = -1 ∧ d c b = -1 ∧ d c s = q ∧ d c t = q) ∨
  (∀ q : ℝ, |q| ≤ 1 → ∃ d, Shift x z c d ∧
    d c a = -1 ∧ d c b = q ∧ d c s = 1 ∧ d c t = q)

lemma Arc.scale (hd : Arc x z c d) (he : Arc x z c e)
    (hde : ∀ i j, d i j = 0 ∨ e i j = 0) {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    Shift x z c (fun i j => p * d i j + q * e i j) := by
  refine ⟨hd.lin he.toFlow p q, ?_⟩
  intro i j
  rcases hde i j with h | h
  · rcases he.signs i j with g | g | g <;> simp [h,g,hq]
  · rcases hd.signs i j with g | g | g <;> simp [h,g,hp]

lemma Arc.signs' (hd : Arc x z c d) (ha : a ∈ ends d c) : d c a = 1 ∨ d c a = -1 :=
  (hd.signs c a).resolve_left (mem_ends.mp ha)

private lemma Site.parallel (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (hd : Arc x z c d) (he : Arc x z c e) (hde : ∀ i j, d i j = 0 ∨ e i j = 0)
    (ha : a ∈ ends d c) (hb : b ∈ ends d c) (hs : s ∈ ends e c) (ht : t ∈ ends e c) :
    Modes x z c a b s t := by
  have h1 := (hde c a).resolve_left (mem_ends.mp ha)
  have h2 := (hde c b).resolve_left (mem_ends.mp hb)
  have h3 := (hde c s).resolve_right (mem_ends.mp hs)
  have h4 := (hde c t).resolve_right (mem_ends.mp ht)
  have h5 : d c b = d c a := by
    by_contra hn
    have hz' := h.rigid hz hd.toFlow (by grind [Arc.signs']) (by rw [h3,h4,add_zero])
    exact mem_ends.mp ha (by simp [hz'])
  have h6 : e c t = e c s := by
    by_contra hn
    have hz' := h.rigid hz he.toFlow (by rw [h1,h2,add_zero]) (by grind [Arc.signs'])
    exact mem_ends.mp hs (by simp [hz'])
  left
  intro q hq
  refine ⟨_, hd.scale he hde (p := -d c a) (q := q * e c s) ?_ ?_, ?_⟩
  · rcases hd.signs' ha with h | h <;> simp [h]
  · rcases he.signs' hs with h | h <;> simp [h,hq]
  · rw [h5,h6,h1,h2,h3,h4]
    rcases hd.signs' ha with u | u <;> rcases he.signs' hs with v | v <;> simp [u,v]

private lemma Site.cross (_h : Site x z c a b s t)
    (hd : Arc x z c d) (he : Arc x z c e) (hde : ∀ i j, d i j = 0 ∨ e i j = 0)
    (ha : a ∈ ends d c) (hb : b ∈ ends e c) (hs : s ∈ ends d c) (ht : t ∈ ends e c)
    (has : d c s = -d c a) (hbt : e c t = e c b) :
    Modes x z c a b s t := by
  have h1 := (hde c a).resolve_left (mem_ends.mp ha)
  have h2 := (hde c b).resolve_right (mem_ends.mp hb)
  have h3 := (hde c s).resolve_left (mem_ends.mp hs)
  have h4 := (hde c t).resolve_right (mem_ends.mp ht)
  right
  intro q hq
  refine ⟨_, hd.scale he hde (p := -d c a) (q := q * e c b) ?_ ?_, ?_⟩
  · rcases hd.signs' ha with h | h <;> simp [h]
  · rcases he.signs' hb with h | h <;> simp [h,hq]
  · rw [has,hbt,h1,h2,h3,h4]
    rcases hd.signs' ha with u | u <;> rcases he.signs' hb with v | v <;> simp [u,v]

private lemma Site.cross_case (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (hd : Arc x z c d) (he : Arc x z c e) (hde : ∀ i j, d i j = 0 ∨ e i j = 0)
    (ha : a ∈ ends d c) (hb : b ∈ ends e c) (hs : s ∈ ends d c) (ht : t ∈ ends e c) :
    ∃ a b s t, Site x z c a b s t ∧ Modes x z c a b s t := by
  have h1 := (hde c a).resolve_left (mem_ends.mp ha)
  have h2 := (hde c b).resolve_right (mem_ends.mp hb)
  have h3 := (hde c s).resolve_left (mem_ends.mp hs)
  have h4 := (hde c t).resolve_right (mem_ends.mp ht)
  have hdet : e c b * d c s - d c a * e c t ≠ 0 := by
    intro h0
    have hh := h.rigid hz (hd.lin he.toFlow (e c b) (-d c a))
      (by rw [h1,h2]; ring) (by rw [h3,h4]; linarith only [h0])
    have h' := congrFun (congrFun hh c) a
    simp only [h1, mul_zero, add_zero, Pi.zero_apply] at h'
    exact (mul_ne_zero (mem_ends.mp hb) (mem_ends.mp ha)) h'
  have hA := hd.signs' ha
  have hB := he.signs' hb
  have hS := hd.signs' hs
  have hT := he.signs' ht
  by_cases hsa : d c s = -d c a
  · exact ⟨_,_,_,_,h,h.cross hd he hde ha hb hs ht hsa (by grind)⟩
  · exact ⟨_,_,_,_,h.swapBoth,h.swapBoth.cross he hd (fun i j => (hde i j).symm)
      hb ha ht hs (by grind) (by grind)⟩

private lemma Site.start (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (hd : Arc x z c d) (he : Arc x z c e) (hde : ∀ i j, d i j = 0 ∨ e i j = 0)
    (hu : ends d c ∪ ends e c = fracRow z c) (ha : a ∈ ends d c) :
    ∃ a b s t, Site x z c a b s t ∧ Modes x z c a b s t := by
  have hother (j : V) (hj : j ∈ fracRow z c) (hn : j ∉ ends d c) : j ∈ ends e c := by
    rw [← hu] at hj
    exact (mem_union.mp hj).resolve_left hn
  obtain ⟨r, hr, hd'⟩ : ∃ r, r ≠ a ∧ ends d c = {a,r} := by
    obtain ⟨p,q,hpq,hpq'⟩ := card_eq_two.mp hd.two
    rw [hpq'] at ha
    rcases mem_insert.mp ha with h | h
    · subst p; exact ⟨q,hpq.symm,hpq'⟩
    · have h' := mem_singleton.mp h
      subst q; exact ⟨p,hpq,hpq'.trans (pair_comm _ _)⟩
  have hr' := hd.ends_sub c (show r ∈ ends d c by simp [hd'])
  rw [h.four] at hr'
  simp only [mem_insert,mem_singleton,hr,false_or] at hr'
  have hb : b ∈ fracRow z c := by simp [h.four]
  have hs : s ∈ fracRow z c := by simp [h.four]
  have ht : t ∈ fracRow z c := by simp [h.four]
  rcases hr' with rfl | rfl | rfl
  · exact ⟨_,_,_,_,h,h.parallel hz hd he hde ha (by simp [hd'])
      (hother _ hs (by simp [hd',h.as'.symm,h.bs.symm]))
      (hother _ ht (by simp [hd',h.at'.symm,h.bt.symm]))⟩
  · exact h.cross_case hz hd he hde ha (hother _ hb (by simp [hd',h.ab.symm,h.bs]))
      (by simp [hd']) (hother _ ht (by simp [hd',h.at'.symm,h.st.symm]))
  · exact h.swapQ.cross_case hz hd he hde ha (hother _ hb (by simp [hd',h.ab.symm,h.bt]))
      (by simp [hd']) (hother _ hs (by simp [hd',h.as'.symm,h.st]))

theorem alternating (hz : HalfOptimal x z) (hs : (rows x z c).card = 2) :
    ∃ a b s t, Site x z c a b s t ∧ Modes x z c a b s t := by
  obtain ⟨a,b,s,t,h⟩ := site_of_split hz hs
  obtain ⟨d,e,hd,he,hde,hu⟩ := arcs hz hs
  have ha : a ∈ ends d c ∪ ends e c := by simp [hu,h.four]
  rcases mem_union.mp ha with ha | ha
  · exact h.start hz hd he hde hu ha
  · exact h.start hz he hd (fun i j => (hde i j).symm) ((union_comm _ _).trans hu) ha

end
end Gap.Incidence
