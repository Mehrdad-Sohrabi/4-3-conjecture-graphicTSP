import Gap.Adjacent

/-!
# Section 5, adjacent-terminal repair on a ring

Use the cheaper of the two supplied closed witnesses. The algorithm
performs two matrix sums, a comparison and one local update per requested
entry. It does not invoke a tour minimization oracle.
-/

namespace Poly.Coupling.Ring
open Gap Finset Slots Replacement Adjacent
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {p a q : V} {m c o : V → V → ℕ}

abbrev Mat (V : Type) := V → V → ℕ

def restore (m : Mat V) (p q i j : V) : ℕ :=
  m i j + (if j = q then if i = p then 1 else 0 else 0) +
    (if j = p then if i = q then 1 else 0 else 0)

def remove (m : Mat V) (p a i j : V) : ℕ :=
  m i j - (if j = a then if i = p then 1 else 0 else 0) -
    (if j = p then if i = a then 1 else 0 else 0)

/-- When pa is absent, exactly one edge incident at a has positive
multiplicity. Remove two copies there without searching for its other end. -/
def peel (m : Mat V) (a i j : V) : ℕ :=
  if i = a ∨ j = a then m i j - 2 else m i j

def reopen (m : Mat V) (p a : V) : Mat V :=
  if 0 < m p a then remove m p a else restore (peel m a) p a

def entries (m : Mat V) : ℕ := ∑ i, ∑ j, m i j

def cheaper (m n : Mat V) : Mat V := if entries m ≤ entries n then m else n

def repair (c o : Mat V) (p a q : V) : Mat V × Mat V :=
  let t := cheaper c (restore o p q)
  (t,reopen t p a)

omit [Fintype V] in
theorem remove_spec (hs : ∀ i j, m i j = m j i) (hne : p ≠ a) (hu : 0 < m p a) :
    m = link (remove m p a) p a 1 := by
  funext i j
  have := hs p a
  unfold link remove
  split_ifs <;> grind

omit [Fintype V] in
theorem peel_spec (hs : ∀ i j, m i j = m j i) (hne : a ≠ q)
    (only : ∀ j, 0 < m a j → j = q) (hm : 2 ≤ m a q) :
    m = link (peel m a) a q 2 := by
  have z (j) (hj : j ≠ q) : m a j = 0 := Nat.eq_zero_of_not_pos fun h => hj (only _ h)
  funext i j
  by_cases hi : i = a
  · subst i
    by_cases hj : j = q
    · subst j
      simp [link,peel,hne,Nat.sub_add_cancel hm]
    simp [link,peel,hj,hne,z j hj]
  by_cases hj : j = a
  · subst j
    by_cases h : i = q
    · subst i
      simp [link,peel,hne,hs q a,Nat.sub_add_cancel hm]
    simp [link,peel,h,hne,hs i a,z i h]
  simp [link,peel,hi,hj]

theorem reopen_present (hpa : G.Adj p a) (hm : Tour G m) (hu : 0 < m p a) :
    OpenTour G p a (remove m p a) ∧ length (remove m p a) + 1 ≤ length m := by
  have he := remove_spec hm.symm hpa.ne hu
  have ht : Tour G (link (remove m p a) p a 1) := he ▸ hm
  refine ⟨⟨(sym_iff _ _ _ _).mp ht.symm, (supp_iff _ hpa _).mp ht.supp,?_,?_⟩,?_⟩
  · intro i
    have h := ht.even i
    rw [link_deg,Nat.even_iff] at h
    have := hpa.ne
    rw [Nat.odd_iff]
    split_ifs at h <;> grind
  · intro S hs hn
    have h := Nat.even_iff.mp (ht.cut_even S)
    have hh := ht.conn S hs hn
    rw [cut_link] at h hh
    split at h <;> split at hh <;> omega
  have hu := congrArg length he
  rw [link_length] at hu
  simpa using hu.symm.le

theorem reopen_correct (hpa : G.Adj p a) (ha : (neigh G a).card = 2) (hm : Tour G m) :
    OpenTour G p a (reopen m p a) ∧ length (reopen m p a) + 1 ≤ length m := by
  unfold reopen
  split
  · exact reopen_present hpa hm (by assumption)
  rename_i hu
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
  have he := peel_spec hm.symm hadj.ne only hk
  refine ⟨reroute hpa hadj hm only he,?_⟩
  change length (link (peel m a) p a 1) + 1 ≤ length m
  have ht := congrArg length he
  rw [link_length] at ht
  rw [link_length]
  norm_num at *
  linarith

omit [DecidableEq V] in
theorem entries_le {m n : Mat V} (h : entries m ≤ entries n) : length m ≤ length n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem cheaper_correct {n : Mat V} (hm : Tour G m) (hn : Tour G n) :
    Tour G (cheaper m n) ∧ length (cheaper m n) ≤ length m ∧ length (cheaper m n) ≤ length n := by
  unfold cheaper
  split
  · exact ⟨hm,le_rfl,entries_le (by assumption)⟩
  exact ⟨hn,entries_le (by omega),le_rfl⟩

/-- A computational version of the adjacent-terminal transfer. All
matrices returned here are specified by executable expressions. -/
theorem repair_correct (hpa : G.Adj p a) (ha : (neigh G a).card = 2)
    (h : H ≤ G) (he : G.Adj p q)
    (hc : Tour H c) (ho : OpenTour H p q o)
    (hb : length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6) :
    Tour G (repair c o p a q).1 ∧ OpenTour G p a (repair c o p a q).2 ∧
    3 * length (repair c o p a q).1 ≤ 4 * (Fintype.card V : ℝ) - 4 ∧
    length (repair c o p a q).1 + 2 * length (repair c o p a q).2 ≤
      4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨hc',ho'⟩ := Shore.lift_states h hc ho
  obtain ⟨hm,h₁,h₂⟩ := cheaper_correct hc' (show Tour G (restore o p q) from Adjacent.add he ho')
  obtain ⟨hs,hl⟩ := reopen_correct hpa ha hm
  refine ⟨hm,hs,?_⟩
  have hd : length (restore o p q) = length o + 1 := by
    change length (link o p q 1) = length o + 1
    simpa using link_length o p q 1
  simp only [repair]
  constructor <;> linarith

end Poly.Coupling.Ring
