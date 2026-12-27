import Gap.Unsplit

/-!
# The degree-penalty theorem

With split vertices eliminated, every fractional edge starts a simple
cycle found by taking the unique non-backtracking continuation. A
putative even cycle gives a nonzero alternating perturbation, impossible
by rigidity. This proves the odd ring statement of Theorem 3.1.
-/

namespace Gap

open Finset Incidence
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z : V → V → ℝ} {a b c : V}

/-- A simple ring of half-edges. The last element repeats the starting
vertex. An injective cycle of length at least three is unambiguous. -/
structure HalfRing (z : V → V → ℝ) (p : ℕ → V) (n : ℕ) : Prop where
  size : 3 ≤ n
  closed : p n = p 0
  nodup : ∀ i < n, ∀ j < n, p i = p j → i = j
  edges : ∀ i < n, z (p i) (p (i+1)) = 1 / 2

lemma HalfOptimal.neighbors (hz : HalfOptimal x z) (hab : Frac (z a b))
    (hac : Frac (z a c)) (hbc : b ≠ c) : fracRow z a = {b,c} := by
  have hsub : ({b,c} : Finset V) ⊆ fracRow z a :=
    insert_subset (mem_fracRow.mpr hab) (singleton_subset_iff.mpr (mem_fracRow.mpr hac))
  exact (eq_of_subset_of_card_le hsub
    (by have := hz.frac_degree a; simp [hbc]; omega)).symm

private lemma continue_edge (hz : HalfOptimal x z) (hab : Frac (z a b)) :
    ∃ c, Frac (z b c) ∧ c ≠ a := by
  have hm : a ∈ fracRow z b := mem_fracRow.mpr (by rw [hz.symm]; exact hab)
  have hsize := hz.frac_degree b
  have hp : 0 < (fracRow z b).card := card_pos.mpr ⟨a, hm⟩
  have he : ((fracRow z b).erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem hm]; omega)
  obtain ⟨c,hc⟩ := he
  exact ⟨c, mem_fracRow.mp (mem_erase.mp hc).2, (mem_erase.mp hc).1⟩

private lemma infinite_path (hz : HalfOptimal x z) (hab : Frac (z a b)) :
    ∃ p : ℕ → V, p 0 = a ∧ p 1 = b ∧
      (∀ i, Frac (z (p i) (p (i+1)))) ∧ (∀ i, p (i+2) ≠ p i) := by
  let E := {e : V × V // Frac (z e.1 e.2)}
  let f : E → E := fun e =>
    ⟨(e.val.2, (continue_edge hz e.property).choose), (continue_edge hz e.property).choose_spec.1⟩
  let q : ℕ → E := Nat.rec ⟨(a,b),hab⟩ (fun _ e => f e)
  refine ⟨fun i => (q i).val.1, rfl, rfl, fun i => (q i).property, ?_⟩
  intro i
  exact (continue_edge hz (q i).property).choose_spec.2

private lemma repeats (p : ℕ → V) : ∃ n : ℕ, ∃ i < n, p i = p n := by
  obtain ⟨i,j,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (Fintype.card V + 1) => p a.val) (by simp)
  have h : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨j.val,i.val,h,heq⟩
  · exact ⟨i.val,j.val,h,heq.symm⟩

theorem HalfOptimal.ring (hz : HalfOptimal x z) (hab : Frac (z a b)) :
    ∃ p n, HalfRing z p n ∧ p 0 = a ∧ p 1 = b := by
  obtain ⟨p,ha,hb,he,hback⟩ := infinite_path hz hab
  let n := Nat.find (repeats p)
  obtain ⟨r,hr,hr'⟩ := Nat.find_spec (repeats p)
  change r < n at hr
  change p r = p n at hr'
  have hmin (i j : ℕ) (hij : i < j) (hj : j < n) : p i ≠ p j :=
    fun h => Nat.find_min (repeats p) hj ⟨i,hij,h⟩
  have hinj (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (h : p i = p j) : i = j := by
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (hmin i j h' hj h).elim
    · exact h'
    · exact (hmin j i h' hi h.symm).elim
  have hgap : r + 3 ≤ n := by
    have h1 : r+1 ≠ n := by
      intro h
      have he' := he r
      rw [h, ← hr', hz.diagonal] at he'
      exact he'.1.false
    have h2 : r+2 ≠ n := fun h => hback r (h ▸ hr'.symm)
    omega
  have hr0 : r = 0 := by
    by_contra hn
    have hL : Frac (z (p r) (p (r-1))) := by
      rw [hz.symm]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using he (r-1)
    have hR := he r
    have hne : p (r-1) ≠ p (r+1) := hmin _ _ (by omega) (by omega)
    have hn' : p (n-1) ∈ fracRow z (p r) := by
      rw [mem_fracRow,hr',hz.symm]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using he (n-1)
    rw [hz.neighbors hL hR hne, mem_insert, mem_singleton] at hn'
    exact hn'.elim (fun h => hmin (r-1) (n-1) (by omega) (by omega) h.symm)
      (fun h => hmin (r+1) (n-1) (by omega) (by omega) h.symm)
  subst r
  exact ⟨p,n,⟨hgap,hr'.symm,hinj,fun i _ => hz.half _ _ (he i)⟩,ha,hb⟩

private def alt (p : ℕ → V) (n : ℕ) (i j : V) :=
  ∑ r ∈ range n, bump (p r) (p (r+1)) ((-1)^r) i j

omit [Fintype V] in
private lemma alt_first {p : ℕ → V} {n : ℕ} (h : HalfRing z p n) :
    alt p n (p 0) (p 1) = 1 := by
  have hn := h.size
  have h01 : p 0 ≠ p 1 := fun h' => by
    have := h.nodup 0 (by omega) 1 (by omega) h'
    omega
  unfold alt
  rw [sum_eq_single 0]
  · simp [bump,h01.symm]
  · intro r hr hr'
    have hlt := mem_range.mp hr
    have h0 : p 0 ≠ p r := fun h' => hr' (h.nodup r hlt 0 (by omega) h'.symm)
    by_cases h1 : p 1 = p r
    · have heq := h.nodup 1 (by omega) r hlt h1
      subst r
      have h2 : p 0 ≠ p 2 := fun h' => by
        have := h.nodup 0 (by omega) 2 (by omega) h'
        omega
      simp [bump,h2,h0]
    · simp [bump,h0,h1]
  · simp [show 0 < n by omega]

private lemma alt_degree {p : ℕ → V} {n : ℕ} (h : HalfRing z p n) (he : Even n) (i : V) :
    deg (alt p n) i = 0 := by
  let f := fun r : ℕ => if i = p r then (-1 : ℝ)^r else 0
  calc
    _ = ∑ r ∈ range n, (f r - f (r+1)) := by
      unfold deg alt
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      simp [bump,f,sum_add_distrib,pow_succ]
      split_ifs <;> ring
    _ = 0 := by rw [sum_range_sub']; simp [f,h.closed,he.neg_one_pow]

lemma HalfOptimal.no_circulation (hz : HalfOptimal x z) {d : V → V → ℝ}
    (hs : ∀ i j, d i j = d j i) (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (hd : ∀ i, deg d i = 0) : d = 0 := by
  refine hz.pair_rigid hs hf ?_
  intro i s hs'
  have hcov := (hz.paired i).1
  have heq : rows x z i = {s} := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hs') (by simpa using no_split hz i) |>.symm
  rw [heq] at hcov
  have hsi : s = fracRow z i := by simpa using hcov
  rw [hsi,← restrict_row hf,hd]

/-- Every simple cycle in the fractional support is odd. -/
theorem HalfOptimal.odd (hz : HalfOptimal x z) {p : ℕ → V} {n : ℕ} (h : HalfRing z p n) :
    Odd n := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have halt : alt p n = 0 := by
    refine hz.no_circulation ?_ ?_ (alt_degree h he)
    · intro i j
      unfold alt
      exact sum_congr rfl fun _ _ => bump_symm _ _ _ _ _
    · intro i j hf
      unfold alt
      apply sum_eq_zero
      intro r hr
      have h1 : ¬ (i = p r ∧ j = p (r+1)) := by
        rintro ⟨rfl,rfl⟩
        exact hf (by norm_num [Frac,h.edges r (mem_range.mp hr)])
      have h2 : ¬ (i = p (r+1) ∧ j = p r) := by
        rintro ⟨rfl,rfl⟩
        rw [hz.symm] at hf
        exact hf (by norm_num [Frac,h.edges r (mem_range.mp hr)])
      unfold bump
      split_ifs <;> grind
  have h1 := alt_first h
  simp [halt] at h1

namespace HalfRing

variable {p q : ℕ → V} {m n : ℕ}

/-- Vertex set, dropping the duplicate terminal vertex. -/
def vertices (p : ℕ → V) (n : ℕ) : Finset V := (range n).image p

omit [Fintype V] in
lemma mem_vertices (h : HalfRing z p n) (r : ℕ) (hr : r ≤ n) : p r ∈ vertices p n := by
  rcases hr.eq_or_lt with e | e
  · rw [e,h.closed]
    exact mem_image.mpr ⟨0,mem_range.mpr (lt_of_lt_of_le (by decide) h.size),rfl⟩
  · exact mem_image.mpr ⟨r,mem_range.mpr e,rfl⟩

lemma closed_support (h : HalfRing z p n) (hz : HalfOptimal x z) {i : V}
    (hi : i ∈ vertices p n) : fracRow z i ⊆ vertices p n := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  have h1 := mem_range.mp hr
  have hn := h.size
  have hf : Frac (z (p r) (p (r+1))) := by norm_num [Frac,h.edges r h1]
  obtain ⟨l,hl,hg,hne⟩ : ∃ l < n, Frac (z (p r) (p l)) ∧ p (r+1) ≠ p l := by
    by_cases h0 : r = 0
    · subst r
      have he := h.edges (n-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n),h.closed] at he
      exact ⟨n-1,by omega,by rw [hz.symm]; norm_num [Frac,he],
        fun hh => by have := h.nodup _ (by omega) _ (by omega) hh; omega⟩
    · have he := h.edges (r-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at he
      refine ⟨r-1,by omega,by rw [hz.symm]; norm_num [Frac,he],?_⟩
      intro hh
      by_cases hr' : r+1 = n
      · rw [hr',h.closed] at hh
        have := h.nodup 0 (by omega) (r-1) (by omega) hh
        omega
      · have := h.nodup (r+1) (by omega) (r-1) (by omega) hh
        omega
  rw [hz.neighbors hf hg hne]
  exact insert_subset (h.mem_vertices _ (by omega)) (singleton_subset_iff.mpr (h.mem_vertices l hl.le))

lemma propagate (h : HalfRing z p n) {S : Finset V}
    (hc : ∀ {i}, i ∈ S → fracRow z i ⊆ S)
    {i : V} (hi : i ∈ vertices p n) (hi' : i ∈ S) : vertices p n ⊆ S := by
  have step (a b : ℕ) (hb : a+b ≤ n) (ha : p a ∈ S) : p (a+b) ∈ S := by
    induction b with
    | zero => simpa using ha
    | succ b ih =>
      have h' := ih (by omega)
      rw [← Nat.add_assoc]
      exact hc h' (mem_fracRow.mpr (by norm_num [Frac,h.edges (a+b) (by omega)]))
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  have hr' := mem_range.mp hr
  have h0 := step r (n-r) (by omega) hi'
  rw [Nat.add_sub_of_le hr'.le,h.closed] at h0
  intro j hj
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
  simpa using step 0 s (by simpa using (mem_range.mp hs).le) h0

theorem disjoint_or_equal (h : HalfRing z p n) (h' : HalfRing z q m) (hz : HalfOptimal x z) :
    Disjoint (vertices p n) (vertices q m) ∨ vertices p n = vertices q m := by
  by_cases hd : Disjoint (vertices p n) (vertices q m)
  · exact .inl hd
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
  exact .inr (Subset.antisymm
    (h.propagate (fun h => h'.closed_support hz h) hi hj)
    (h'.propagate (fun h' => h.closed_support hz h') hj hi))

end HalfRing

/-- Vertex-disjoint odd rings on the fractional support, with no isolated
half-edges or extra fractional incidences at any vertex. -/
structure OddRings (z : V → V → ℝ) : Prop where
  degree : ∀ i, (fracRow z i).card = 0 ∨ (fracRow z i).card = 2
  half : ∀ i j, Frac (z i j) → z i j = 1/2
  ring : ∀ i j, Frac (z i j) → ∃ p n, HalfRing z p n ∧ p 0 = i ∧ p 1 = j
  odd : ∀ p n, HalfRing z p n → Odd n
  disjoint : ∀ p n q m, HalfRing z p n → HalfRing z q m →
    Disjoint (HalfRing.vertices p n) (HalfRing.vertices q m) ∨
      HalfRing.vertices p n = HalfRing.vertices q m

theorem HalfOptimal.oddRings (hz : HalfOptimal x z) : OddRings z :=
  ⟨hz.frac_degree, hz.half, fun _ _ => hz.ring, fun _ _ => hz.odd,
    fun _ _ _ _ h h' => h.disjoint_or_equal h' hz⟩

/-- Theorem 3.1 of the draft. The point attains the minimum on the given
support, has integral degrees, and is an odd-ring cover before trimming. -/
theorem degree_penalty [DecidableEq V] {G : SimpleGraph V}
    (hn : 4 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x) :
    ∃ z, PenaltyOptimal x z ∧ (∀ i, ∃ n : ℕ, deg z i = (n : ℝ)) ∧ OddRings z ∧
      penalty z ≤ 2 * (cost x - (Fintype.card V : ℝ)) ∧
      ∀ i j, deg x i < 3 → 2 < deg z i → deg x j < 3 → z i j = 0 := by
  obtain ⟨z,hz,hb⟩ := exists_half_optimal hn hx hc
  refine ⟨z,hz.toPenaltyOptimal,hz.integral,hz.oddRings,hb,?_⟩
  intro i j hi hd hj
  by_cases h : i = j
  · subst j; exact hz.diagonal i
  exact le_antisymm (not_lt.mp fun hp => hd.not_ge (hz.low_degree h hi hj hp)) (hz.nonneg i j)

end
end Gap
