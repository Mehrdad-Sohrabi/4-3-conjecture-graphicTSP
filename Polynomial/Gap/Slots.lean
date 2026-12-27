import Gap.Common

/-!
# Marking unit incidences (Section 4)

For a simple unit graph U, each vertex marks as many neighbors as its
capacity allows. Both endpoints must mark an edge for it to survive.
The aggregate vacancy estimate applies to every such choice, including
after switches. A second graph F records the forbidden pairs of neighbors.
-/

noncomputable section
namespace Gap.Slots
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

def neigh (U : SimpleGraph V) (v : V) : Finset V :=
  univ.filter fun w => U.Adj v w

omit [DecidableEq V] in
@[simp] theorem mem_neigh {U : SimpleGraph V} {i j : V} : j ∈ neigh U i ↔ U.Adj i j := by
  simp [neigh]

structure Full (U : SimpleGraph V) (cap : V → ℕ) (marks : V → Finset V) : Prop where
  subset : ∀ i, marks i ⊆ neigh U i
  card : ∀ i, (marks i).card = min (cap i) (neigh U i).card

def kept (marks : V → Finset V) (i : V) : Finset V :=
  (marks i).filter fun j => i ∈ marks j

omit [Fintype V] in
@[simp] theorem mem_kept {m : V → Finset V} {i j : V} :
    j ∈ kept m i ↔ j ∈ m i ∧ i ∈ m j := by simp [kept]

omit [Fintype V] in
theorem kept_symm {m : V → Finset V} {i j : V} :
    j ∈ kept m i ↔ i ∈ kept m j := by simp [and_comm]

variable {U F : SimpleGraph V} {cap : V → ℕ} {m : V → Finset V}

theorem Full.kept_le (hm : Full U cap m) (i : V) : (kept m i).card ≤ cap i :=
  (card_le_card (filter_subset _ _)).trans (by rw [hm.card]; exact min_le_left _ _)

private def lost (m : V → Finset V) (i : V) : Finset V :=
  (m i).filter fun j => i ∉ m j

/-- Charge every lost mark to its unmarked reverse incidence. -/
private theorem lost_le (hm : Full U cap m) :
    (∑ i, (lost m i).card) ≤ ∑ j, (neigh U j \ m j).card := by
  calc
    _ = ∑ i, ∑ j, if j ∈ m i ∧ i ∉ m j then (1:ℕ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      simp [lost, ← filter_filter]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      refine card_le_card ?_
      intro i hi
      obtain ⟨hij,hji⟩ := (mem_filter.mp hi).2
      exact mem_sdiff.mpr ⟨mem_neigh.mpr (mem_neigh.mp (hm.subset i hij)).symm,hji⟩

/-- Total vacant slots are bounded by the absolute incidence penalty. -/
theorem slot_bound (hm : Full U cap m) :
    (∑ i, ((cap i : ℝ) - (kept m i).card)) ≤
      ∑ i, |((neigh U i).card : ℝ) - cap i| := by
  have hp (i : V) : |((neigh U i).card : ℝ) - cap i| =
      ((cap i : ℝ) - (m i).card) + (neigh U i \ m i).card := by
    rw [card_sdiff_of_subset (hm.subset i), Nat.cast_sub (card_le_card (hm.subset i)), hm.card]
    rcases le_total (cap i) (neigh U i).card with h|h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      ring
    · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
      ring
  have hv (i : V) : ((cap i : ℝ) - (kept m i).card) =
      ((cap i : ℝ) - (m i).card) + (lost m i).card := by
    have h : (kept m i).card + (lost m i).card = (m i).card :=
      card_filter_add_card_filter_not (s:=m i) (fun j => i ∈ m j)
    rw [← h, Nat.cast_add]
    ring
  simp_rw [hp,hv]
  rw [sum_add_distrib, sum_add_distrib]
  have h : ((∑ i, (lost m i).card : ℕ) : ℝ) ≤ ((∑ j, (neigh U j \ m j).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr (lost_le hm)
  push_cast at h
  linarith

theorem slot_bound_nat (hm : Full U cap m) :
    ((∑ i, (cap i - (kept m i).card) : ℕ) : ℝ) ≤
      ∑ i, |((neigh U i).card : ℝ) - cap i| := by
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_sub (hm.kept_le _)]
  exact slot_bound hm

/-- No two marks at a vertex form a forbidden pair. -/
def Compatible (F : SimpleGraph V) (m : V → Finset V) : Prop :=
  ∀ v, ∀ a ∈ m v, ∀ b ∈ m v, ¬ F.Adj a b

/-- The exceptional noncorner has exactly the three vertices of a triangular
ring as its unit neighbors. -/
def Exception (U F : SimpleGraph V) (v : V) : Prop :=
  (neigh U v).card = 3 ∧ ∀ a ∈ neigh U v, ∀ b ∈ neigh U v, a ≠ b → F.Adj a b

/-- The forbidden-pair graph has maximum degree two. In particular it can
be a union of vertex-disjoint ring cycles and isolated vertices. -/
def DegreeTwo (F : SimpleGraph V) : Prop := ∀ v, (neigh F v).card ≤ 2

/-- A noncorner with exactly two unit incidences has no forbidden return.
This is the property supplied by the low-triangle test or the exceptional
high-corner operation before marking. -/
def SafeTwo (U F : SimpleGraph V) (cap : V → ℕ) : Prop :=
  ∀ v, cap v = 2 → (neigh U v).card = 2 →
    ∀ a ∈ neigh U v, ∀ b ∈ neigh U v, ¬ F.Adj a b

theorem good_pair {v : V} (hF : DegreeTwo F) (hd : 3 ≤ (neigh U v).card)
    (he : ¬ Exception U F v) :
    ∃ a ∈ neigh U v, ∃ b ∈ neigh U v, a ≠ b ∧ ¬ F.Adj a b := by
  by_contra! h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (neigh U v).card by omega)
  have hs : (neigh U v).erase a ⊆ neigh F a := by
    intro b hb
    obtain ⟨hne,hm⟩ := mem_erase.mp hb
    exact mem_neigh.mpr (h _ ha _ hm hne.symm)
  have hle := (card_le_card hs).trans (hF a)
  rw [card_erase_of_mem ha] at hle
  exact he ⟨by omega,h⟩

private theorem local_choice (hF : DegreeTwo F) (hc : ∀ v, cap v ≤ 2)
    (hs : SafeTwo U F cap) (he : ∀ v, cap v = 2 → ¬ Exception U F v) (v : V) :
    ∃ A : Finset V, A ⊆ neigh U v ∧ A.card = min (cap v) (neigh U v).card ∧
      ∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b := by
  by_cases h : min (cap v) (neigh U v).card ≤ 1
  · obtain ⟨A,hA,hcard⟩ := le_card_iff_exists_subset_card.mp
      (min_le_right (cap v) (neigh U v).card)
    refine ⟨A,hA,hcard,?_⟩
    intro a ha b hb hab
    exact hab.ne (card_le_one.mp (hcard.le.trans h) a ha b hb)
  have hcap : cap v = 2 := by have := hc v; omega
  have hmin : min (cap v) (neigh U v).card = 2 := by omega
  by_cases hd : (neigh U v).card = 2
  · exact ⟨neigh U v,Subset.rfl,hd.trans hmin.symm,hs v hcap hd⟩
  obtain ⟨a,ha,b,hb,hab,hgood⟩ := good_pair hF (v:=v) (U:=U) (by omega) (he v hcap)
  refine ⟨{a,b}, insert_subset ha (singleton_subset_iff.mpr hb), (card_pair hab).trans hmin.symm, ?_⟩
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all [F.adj_comm]

theorem exists_compatible (hF : DegreeTwo F) (hc : ∀ v, cap v ≤ 2)
    (hs : SafeTwo U F cap) (he : ∀ v, cap v = 2 → ¬ Exception U F v) :
    ∃ m, Full U cap m ∧ Compatible F m := by
  choose m hm using local_choice hF hc hs he
  exact ⟨m,⟨fun v => (hm v).1, fun v => (hm v).2.1⟩,fun v => (hm v).2.2⟩

/-- A triangular exception is an isolated four-vertex component of U ∪ F.
Its edges v-a-b-c-v form a paid cycle. A unit of penalty at v pays for it. -/
theorem paid_four_cycle {v : V} (hF : DegreeTwo F)
    (hcorner : ∀ u w, F.Adj u w → (neigh U u).card ≤ 1)
    (he : Exception U F v) :
    ∃ a b c, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      U.Adj v a ∧ F.Adj a b ∧ F.Adj b c ∧ U.Adj c v ∧
      (∀ u ∈ ({v,a,b,c} : Finset V), ∀ w, U.Adj u w ∨ F.Adj u w → w ∈ ({v,a,b,c} : Finset V)) ∧
      |((neigh U v).card : ℝ) - 2| = 1 := by
  obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := card_eq_three.mp he.1
  have ha : U.Adj v a := mem_neigh.mp (by rw [heq]; simp)
  have hb : U.Adj v b := mem_neigh.mp (by rw [heq]; simp)
  have hc : U.Adj v c := mem_neigh.mp (by rw [heq]; simp)
  have hab' := he.2 a (mem_neigh.mpr ha) b (mem_neigh.mpr hb) hab
  have hbc' := he.2 b (mem_neigh.mpr hb) c (mem_neigh.mpr hc) hbc
  refine ⟨a,b,c,ha.ne,hb.ne,hc.ne,hab,hac,hbc,ha,hab',hbc',hc.symm,?_,by norm_num [he.1]⟩
  intro u hu w hw
  have hmem : w ∈ ({v,a,b,c} : Finset V) ↔ w = v ∨ w ∈ neigh U v := by rw [heq,mem_insert]
  rw [hmem]
  rw [mem_insert, ← heq] at hu
  rcases hu with rfl|hum
  · rcases hw with h|h
    · exact Or.inr (mem_neigh.mpr h)
    · have := hcorner _ _ h
      have := he.1
      omega
  · have hsub : (neigh U v).erase u ⊆ neigh F u := by
      intro i hi
      obtain ⟨hine,hi'⟩ := mem_erase.mp hi
      exact mem_neigh.mpr (he.2 _ hum _ hi' hine.symm)
    have heF : (neigh U v).erase u = neigh F u :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hum,he.1]; exact hF u)
    rcases hw with h|h
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((neigh U v).erase u).card by
        rw [card_erase_of_mem hum,he.1]; decide)
      have hle := hcorner u i (mem_neigh.mp (hsub hi))
      exact Or.inl (card_le_one.mp hle w (mem_neigh.mpr h) v
        (mem_neigh.mpr (mem_neigh.mp hum).symm))
    · exact Or.inr (mem_erase.mp (heF.symm ▸ mem_neigh.mpr h)).2

/-- In a graph of maximum degree two, such a set is a union of cycle
components, possibly empty. -/
def Closed (m : V → Finset V) (S : Finset V) : Prop :=
  ∀ v ∈ S, (kept m v).card = 2 ∧ kept m v ⊆ S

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
private theorem saturated (hm : Full U cap m) (hc : ∀ v, cap v ≤ 2) (hS : Closed m S)
    {i : V} (hi : i ∈ S) : kept m i = m i := by
  refine eq_of_subset_of_card_le (filter_subset _ _) ?_
  rw [hm.card, (hS i hi).1]
  exact (min_le_left _ _).trans (hc i)

/-- Changing only the marks at v cannot introduce any new cycle that avoids v. -/
private theorem away {m' : V → Finset V} {v : V} (hm : Full U cap m)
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
private theorem broken {m' : V → Finset V} {v a b : V} (hm : Full U cap m)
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

/-- Existing marks may be changed to break every cycle containing
a vertex of excess unit degree, while keeping all local conditions. -/
theorem switch_cycles (hm : Full U cap m) (hg : Compatible F m)
    (hc : ∀ i, cap i ≤ 2) (hcorner : ∀ i j, F.Adj i j → cap i ≤ 1) :
    ∃ m', Full U cap m' ∧ Compatible F m' ∧
      ∀ T, Closed m' T → ∀ v ∈ T, (neigh U v).card ≤ 2 := by
  let cycles := fun p : V → Finset V => univ.filter (Closed p)
  let candidates := univ.filter fun p : V → Finset V => Full U cap p ∧ Compatible F p
  have hne : candidates.Nonempty := ⟨m,mem_filter.mpr ⟨mem_univ _,hm,hg⟩⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image candidates (fun p => (cycles p).card) hne
  obtain ⟨hfull,hgood⟩ := (mem_filter.mp hp).2
  refine ⟨p,hfull,hgood,?_⟩
  intro T hT v hv
  by_contra! hdeg
  have hsat := saturated hfull hc hT hv
  have hcard : (p v).card = 2 := hsat ▸ (hT v hv).1
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card (hcard.trans_lt hdeg)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (p v).card by omega)
  have haT : a ∈ T := (hT v hv).2 (hsat.symm ▸ ha)
  have hneab : a ≠ b := by grind
  have hsafe : ¬ F.Adj a b := by
    intro h
    have hle := (hfull.kept_le a).trans (hcorner _ _ h)
    rw [(hT a haT).1] at hle
    omega
  let q := Function.update p v {a,b}
  have he (i : V) (hi : i ≠ v) : q i = p i := Function.update_of_ne hi _ _
  have hv' : q v = {a,b} := Function.update_self _ _ _
  have hq : Full U cap q := by
    constructor
    · intro i
      by_cases hi : i = v
      · rw [hi,hv']
        exact insert_subset (hfull.subset v ha) (singleton_subset_iff.mpr hb)
      · rw [he i hi]
        exact hfull.subset i
    · intro i
      by_cases hi : i = v
      · rw [hi,hv',card_pair hneab, ← hfull.card]
        exact hcard.symm
      · rw [he i hi]
        exact hfull.card i
  have hqg : Compatible F q := by
    intro i
    by_cases hi : i = v
    · rw [hi,hv']
      intro j hj k hk
      simp only [mem_insert,mem_singleton] at hj hk
      rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> simp_all [F.adj_comm]
    · rw [he i hi]
      exact hgood i
  have hsub : cycles q ⊂ cycles p := by
    refine ⟨?_,?_⟩
    · intro A hA
      have hC := (mem_filter.mp hA).2
      have hvA := broken hfull hq hc he hv' haT hbn hT hv hC
      exact mem_filter.mpr ⟨mem_univ _,away hfull hc he hC hvA⟩
    · intro h
      have hC := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ T,hT⟩))).2
      exact broken hfull hq hc he hv' haT hbn hT hv hC hv
  exact not_le.mpr (card_lt_card hsub) (hmin q (mem_filter.mpr ⟨mem_univ _,hq,hqg⟩))

/-! ## Treating all exceptional components at once -/

def centers (U F : SimpleGraph V) : Finset V := univ.filter (Exception U F)

def removed (U F : SimpleGraph V) : Finset V :=
  univ.filter fun w => ∃ v, Exception U F v ∧ (w = v ∨ U.Adj v w)

/-- Delete a forbidden pair precisely when it lies among the three
neighbors of an exceptional center. -/
private def adjusted (U F : SimpleGraph V) : SimpleGraph V where
  Adj i j := F.Adj i j ∧ ¬ ∃ v, Exception U F v ∧ U.Adj v i ∧ U.Adj v j
  symm := ⟨fun i j h => ⟨h.1.symm, by
    rintro ⟨v,hv,hj,hi⟩
    exact h.2 ⟨v,hv,hi,hj⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem not_exception (v : V) : ¬ Exception U (adjusted U F) v := by
  intro he
  have he' : Exception U F v := ⟨he.1, fun a ha b hb hne => (he.2 a ha b hb hne).1⟩
  obtain ⟨a,b,c,hab,_,_,heq⟩ := card_eq_three.mp he.1
  have ha : a ∈ neigh U v := by rw [heq]; simp
  have hb : b ∈ neigh U v := by rw [heq]; simp
  exact (he.2 a ha b hb hab).2 ⟨v,he',mem_neigh.mp ha,mem_neigh.mp hb⟩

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

/-- Distinct exceptional centers have disjoint four-vertex components. -/
theorem exception_disjoint
    (hcorner : ∀ i j, F.Adj i j → cap i = 1 ∧ (neigh U i).card ≤ 1)
    {v w : V} (hv : Exception U F v) (hw : Exception U F w) (hne : v ≠ w) :
    Disjoint (insert v (neigh U v)) (insert w (neigh U w)) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  rcases mem_insert.mp hi with rfl|hiv <;> rcases mem_insert.mp hj with rfl|hiw
  · exact hne rfl
  · have := (leaf hcorner hw hiw).2
    rw [hv.1] at this
    omega
  · have := (leaf hcorner hv hiv).2
    rw [hw.1] at this
    omega
  · exact hne (leaf_unique hcorner hv (mem_neigh.mp hiv) (mem_neigh.mp hiw))

/-- Each exceptional center misses a leaf. This leaf has a vacant slot,
so replacing the entire component by a paid cycle fits the slot budget. -/
private theorem charge_exceptions (hm : Full U cap m) (hc : ∀ i, cap i ≤ 2)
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

/-- The marking result with all triangular exceptions included. The paid
component at each center is given by `paid_four_cycle`. The remaining graph
has no forbidden return, and unit cycles only use vertices with exactly
two unit incidences. -/
theorem marking (hF : DegreeTwo F) (hc : ∀ i, cap i ≤ 2)
    (hcorner : ∀ i j, F.Adj i j → cap i = 1 ∧ (neigh U i).card ≤ 1)
    (hs : SafeTwo U F cap) :
    ∃ m, Full U cap m ∧
      (∀ v ∉ removed U F, ∀ a ∈ kept m v, ∀ b ∈ kept m v, ¬ F.Adj a b) ∧
      (∀ T, Closed m T → ∀ v ∈ T, (neigh U v).card = 2) ∧
      (((centers U F).card + ∑ i ∈ (removed U F)ᶜ, (cap i - (kept m i).card) : ℕ) : ℝ)
        ≤ ∑ i, |((neigh U i).card : ℝ) - cap i| := by
  have hd : DegreeTwo (adjusted U F) := by
    intro i
    refine le_trans (card_le_card ?_) (hF i)
    exact fun j hj => mem_neigh.mpr (mem_neigh.mp hj).1
  have hsafe : SafeTwo U (adjusted U F) cap := by
    intro v hv hd a ha b hb hab
    exact hs v hv hd a ha b hb hab.1
  obtain ⟨p,hp,hg⟩ := exists_compatible hd hc hsafe (fun v _ => not_exception v)
  obtain ⟨m,hm,hmg,hsw⟩ := switch_cycles hp hg hc
    (fun i j h => (hcorner i j h.1).1.le)
  refine ⟨m,hm,?_,?_,?_⟩
  · intro v hv a ha b hb hab
    have ha' := (mem_kept.mp ha).1
    have hb' := (mem_kept.mp hb).1
    apply hmg v a ha' b hb'
    refine ⟨hab,?_⟩
    rintro ⟨w,hw,hwa,_⟩
    have he := leaf_unique hcorner hw hwa (mem_neigh.mp (hm.subset v ha'))
    exact hv (mem_filter.mpr ⟨mem_univ _,w,hw,Or.inl he.symm⟩)
  · intro T hT v hv
    have hl : (kept m v).card ≤ (neigh U v).card :=
      card_le_card (Subset.trans (filter_subset _ _) (hm.subset v))
    rw [(hT _ hv).1] at hl
    exact le_antisymm (hsw T hT v hv) hl
  · apply le_trans _ (slot_bound_nat hm)
    apply Nat.cast_le.mpr
    exact (Nat.add_le_add_right (charge_exceptions hm hc hcorner) _).trans
      (le_of_eq (sum_add_sum_compl (removed U F) (fun i => cap i - (kept m i).card)))

end Gap.Slots
