import Gap.Delete
import Gap.Patch

/-! # Adjacent terminal saving, Section 9.3

A vertex of host degree two adjacent to the other terminal gives an
open state cheaper than any closed state. No connectivity hypothesis
beyond existence of the closed state is necessary.
-/
open Finset
open scoped Classical
noncomputable section
namespace Gap.Adjacent
open Slots Replacement
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {m n : V → V → ℕ} {p a q : V}

omit [Fintype V] in
theorem withdraw (hm : ∀ i j, m i j = m j i) (h : a ≠ q) (k : ℕ) (hk : k ≤ m a q) :
    ∃ n, m = link n a q k := by
  let n := fun i j => m i j - (if j = q then if i = a then k else 0 else 0) -
    (if j = a then if i = q then k else 0 else 0)
  refine ⟨n,?_⟩
  funext i j
  have := hm a q
  unfold link n
  split_ifs <;> grind

omit [Fintype V] in
theorem sym_iff (n : V → V → ℕ) (p a : V) (k : ℕ) :
    (∀ i j, link n p a k i j = link n p a k j i) ↔ (∀ i j, n i j = n j i) := by
  constructor <;> intro h i j <;> specialize h i j <;> unfold link at * <;>
    split_ifs at * <;> omega

omit [Fintype V] in
theorem supp_iff (n : V → V → ℕ) (hpa : G.Adj p a) (k : ℕ) :
    (∀ i j, ¬ G.Adj i j → link n p a k i j = 0) ↔ (∀ i j, ¬ G.Adj i j → n i j = 0) := by
  have := hpa.symm
  constructor <;> intro h i j hij <;> specialize h i j hij <;>
    unfold link at * <;> split_ifs at * <;> grind

theorem cut_link (n : V → V → ℕ) (p a : V) (k : ℕ) (A : Finset V) :
    cut (link n p a k) A = cut n A + if p ∈ A ↔ a ∈ A then 0 else k := by
  by_cases hp : p ∈ A <;> by_cases ha : a ∈ A <;> simp [link,cut,sum_add_distrib,hp,ha]

theorem add (hpa : G.Adj p a) (ho : OpenTour G p a n) :
    Tour G (link n p a 1) := by
  refine ⟨(sym_iff _ _ _ _).mpr ho.symm, (supp_iff _ hpa _).mpr ho.supp,?_,?_⟩
  · intro i
    have ht := ho.odd i
    rw [Nat.odd_iff] at ht
    have := hpa.ne
    rw [link_deg,Nat.even_iff]
    split_ifs <;> grind
  · intro S hs hn
    rw [cut_link]
    exact lt_of_lt_of_le (ho.conn S hs hn) (Nat.le_add_right _ _)

theorem used (hpa : G.Adj p a) (hm : Tour G m) (h : 0 < m p a) :
    ∃ o, OpenTour G p a o ∧ length o + 1 ≤ length m := by
  obtain ⟨o,rfl⟩ := withdraw hm.symm hpa.ne 1 h
  refine ⟨o,⟨(sym_iff _ _ _ _).mp hm.symm, (supp_iff _ hpa _).mp hm.supp,?_,?_⟩,
    by rw [link_length];simp⟩
  · intro i
    have ht := hm.even i
    rw [link_deg,Nat.even_iff] at ht
    have := hpa.ne
    rw [Nat.odd_iff]
    split_ifs at ht <;> grind
  · intro S hs hn
    have ht := Nat.even_iff.mp (hm.cut_even S)
    have hh := hm.conn S hs hn
    rw [cut_link] at ht hh
    split at ht <;> split at hh <;> omega

theorem all_same (hm : Tour G m) (f : V → Prop)
    (h : ∀ i j, 0 < m i j → (f i ↔ f j)) (i j : V) : f i ↔ f j := by
  have forward (i j : V) (hi : f i) : f j := by
    by_contra hj
    let A := univ.filter f
    have hi' : i ∈ A := mem_filter.mpr ⟨mem_univ _,hi⟩
    have hj' : j ∉ A := fun h => hj (mem_filter.mp h).2
    have hp := hm.conn A ⟨i,hi'⟩ (by intro he;rw [he] at hj';simp at hj')
    apply hp.ne'
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    exact Nat.eq_zero_of_not_pos fun he => mem_compl.mp hv
      (mem_filter.mpr ⟨mem_univ _,(h u v he).mp (mem_filter.mp hu).2⟩)
  exact ⟨forward i j, forward j i⟩

theorem reroute (hpa : G.Adj p a) (haq : G.Adj a q) (hm : Tour G m)
    (hq : ∀ j, 0 < m a j → j = q) (he : m = link n a q 2) :
    OpenTour G p a (link n p a 1) := by
  have hn : Patch.EvenParts G n := by
    rw [he] at hm
    refine ⟨(sym_iff _ _ _ _).mp hm.symm,(supp_iff _ haq _).mp hm.supp,fun i => ?_⟩
    have h := hm.even i
    rw [link_deg,Nat.even_iff] at h
    rw [Nat.even_iff]
    split_ifs at h <;> omega
  refine ⟨(sym_iff _ _ _ _).mpr hn.symm,(supp_iff _ hpa _).mpr hn.supp,?_,?_⟩
  · intro i
    have ht := Nat.even_iff.mp (hn.even i)
    have := hpa.ne
    rw [link_deg,Nat.odd_iff]
    split_ifs <;> grind
  · intro S hs hS
    rw [cut_link]
    split
    · rename_i hiff
      rw [add_zero]
      by_contra! hz
      have heq := hn.stable (Nat.eq_zero_of_le_zero hz)
      let f := fun i => if i = a then q ∈ S else i ∈ S
      have hf (i j : V) (hij : 0 < m i j) : f i ↔ f j := by
        by_cases hi : i = a
        · subst i
          rw [hq j hij];simp [f]
        by_cases hj : j = a
        · subst j
          rw [hq i (by rw [hm.symm];exact hij)];simp [f]
        rw [he] at hij
        simp [link,hi,hj] at hij
        simpa [f,hi,hj] using heq i j hij
      have hc (i : V) : i ∈ S ↔ p ∈ S := by
        by_cases h : i = a
        · exact h.symm ▸ hiff.symm
        simpa [f,h,hpa.ne] using all_same hm _ hf i p
      obtain ⟨r,hr⟩ := hs
      exact hS (eq_univ_of_forall fun i => (hc i).mpr ((hc r).mp hr))
    omega

theorem shorter (hpa : G.Adj p a) (ha : (neigh G a).card = 2) (hm : Tour G m) :
    ∃ o, OpenTour G p a o ∧ length o + 1 ≤ length m := by
  by_cases hu : 0 < m p a
  · exact used hpa hm hu
  have hp := mem_neigh.mpr hpa.symm
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((neigh G a).erase p).card by
    rw [card_erase_of_mem hp,ha];decide)
  have hadj := mem_neigh.mp (mem_erase.mp hq).2
  have only (j : V) (hj : 0 < m a j) : j = q := by
    have hn : G.Adj a j := by_contra fun h => hj.ne' (hm.supp a j h)
    have hjp : j ≠ p := by rintro rfl;exact hu (by rwa [hm.symm])
    exact card_le_one.mp (by rw [card_erase_of_mem hp,ha])
      j (mem_erase.mpr ⟨hjp,mem_neigh.mpr hn⟩) q hq
  have hsum : deg m a = m a q := by
    rw [deg,sum_eq_single q]
    · exact fun j _ hj => Nat.eq_zero_of_not_pos fun h => hj (only _ h)
    simp
  have hk : 2 ≤ m a q := by
    have hh := hm.conn _ (singleton_nonempty a)
      (by intro he;have := mem_univ p;rw [← he,mem_singleton] at this;exact hpa.ne this)
    have hl : cut m {a} ≤ deg m a := by
      rw [cut,sum_singleton]
      exact sum_le_sum_of_subset (subset_univ _)
    have := Nat.even_iff.mp (hm.even a)
    omega
  obtain ⟨n,he⟩ := withdraw hm.symm hadj.ne 2 hk
  exact ⟨_,reroute hpa hadj hm only he,by rw [he,link_length,link_length];norm_num;linarith⟩

/-- Turn a strict estimate for the endpoints of a deleted edge into
the strict estimate for adjacent terminals on the original piece. -/
theorem transfer {H : SimpleGraph V} (hpa : G.Adj p a) (ha : (neigh G a).card = 2)
    (h : H ≤ G) (he : G.Adj p q)
    (hs : ∃ c o, Tour H c ∧ OpenTour H p q o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6) :
    ∃ c o, Tour G c ∧ OpenTour G p a o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨c,o,hc,ho,hb⟩ := hs
  obtain ⟨ht,hu⟩ := Shore.lift_states h hc ho
  obtain ⟨t,ht',hopt⟩ := tsp_attained ⟨_,ht⟩
  obtain ⟨s,hs',hle⟩ := shorter hpa ha ht'
  have hv := (add he hu).tsp_le
  rw [link_length] at hv
  norm_num at hv
  exact ⟨t,s,ht',hs',by linarith [ht.tsp_le]⟩

end Gap.Adjacent
