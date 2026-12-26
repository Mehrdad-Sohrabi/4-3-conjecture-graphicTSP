import Gap.Half

/-!
# Alternating arcs at a split vertex

Delete the two rows of a split vertex c and fix any one entry at c to
zero. The dimension bound gives a nonzero solution on the remaining
rows. It is alternating in every pair away from c. Its support has even
degree at c by the handshake identity, hence exactly two incidences.
Two such solutions avoiding different incidences give disjoint arcs.
This is the algebraic counterpart of opening the split cycles at c.
-/

namespace Gap.Incidence

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z d e : V → V → ℝ} {c a b s t : V}

structure Flow (x z : V → V → ℝ) (c : V) (d : V → V → ℝ) : Prop where
  symm : ∀ i j, d i j = d j i
  fixed : ∀ i j, ¬ Frac (z i j) → d i j = 0
  pair : ∀ i, i ≠ c → ∀ a b, a ≠ b → ({a,b} : Finset V) ∈ rows x z i →
    d i a + d i b = 0

lemma Flow.rigid (hd : Flow x z c d) (hz : HalfOptimal x z)
    (hc : ∀ a b, a ≠ b → ({a,b} : Finset V) ∈ rows x z c → d c a + d c b = 0) : d = 0 := by
  apply hz.pair_rigid hd.symm hd.fixed
  intro i u hu
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (((hz.paired i).2 u hu).1)
  rw [sum_pair hab]
  by_cases h : i = c
  · subst i; exact hc a b hab hu
  · exact hd.pair i h a b hab hu

lemma Flow.vanish (hd : Flow x z c d) (hz : HalfOptimal x z)
    (hc : ∀ i, d c i = 0) : d = 0 :=
  hd.rigid hz fun a b _ _ => by rw [hc, hc, add_zero]

lemma Flow.map (hd : Flow x z c d) (f : ℝ → ℝ) (ho : ∀ r, f (-r) = -f r) :
    Flow x z c (fun i j => f (d i j)) := by
  have h0 : f 0 = 0 := by have := ho 0; rw [neg_zero] at this; linarith
  refine ⟨fun i j => by rw [hd.symm], fun i j h => by rw [hd.fixed i j h, h0], ?_⟩
  intro i hi a b hab hs
  rw [eq_neg_of_add_eq_zero_left (hd.pair i hi a b hab hs), ho, neg_add_cancel]

lemma Flow.inter (hd : Flow x z c d) (he : Flow x z c e) :
    Flow x z c (fun i j => if e i j = 0 then 0 else d i j) := by
  refine ⟨fun i j => by rw [hd.symm, he.symm], fun i j h => by simp [hd.fixed i j h], ?_⟩
  intro i hi a b hab hs
  rw [eq_neg_of_add_eq_zero_left (he.pair i hi a b hab hs)]
  simp only [neg_eq_zero]
  split
  · simp
  · exact hd.pair i hi a b hab hs

lemma Flow.lin (hd : Flow x z c d) (he : Flow x z c e) (p q : ℝ) :
    Flow x z c (fun i j => p * d i j + q * e i j) := by
  refine ⟨fun i j => by rw [hd.symm, he.symm], fun i j h => by
    simp [hd.fixed i j h, he.fixed i j h], ?_⟩
  intro i hi a b hab hs
  rw [eq_neg_of_add_eq_zero_left (hd.pair i hi a b hab hs),
    eq_neg_of_add_eq_zero_left (he.pair i hi a b hab hs)]
  ring

lemma flow_exists (hz : HalfOptimal x z) (hs : (rows x z c).card = 2) (a : V) :
    ∃ d, Flow x z c d ∧ d c a = 0 ∧ d ≠ 0 := by
  by_contra! h
  let R := fun i => if i = c then ({{a}} : Finset (Finset V)) else rows x z i
  have hb := rank_split hz.symm hz.diagonal R (fun t : Empty => t.elim) (by
    intro d hd hf hr _
    apply h d
    · refine ⟨hd, hf, ?_⟩
      intro i hi a b hab hp
      have := hr i {a,b} (by simpa [R,hi] using hp)
      rwa [sum_pair hab] at this
    · simpa using hr c {a} (by simp [R]))
  have hlt : (∑ i, (R i).card) < ∑ i, (rows x z i).card := by
    apply sum_lt_sum
    · intro i _
      by_cases hi : i = c
      · subst i; simp [R, hs]
      · simp [R, hi]
    · exact ⟨c, mem_univ _, by simp [R, hs]⟩
  have he : (∑ i, (fracRow z i).card) = 2 * ∑ i, (rows x z i).card := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => (all_slots hz.toPenaltyOptimal hz.diagonal i).symm
  rw [he, Fintype.card_empty] at hb
  omega

def ends (d : V → V → ℝ) (i : V) := univ.filter fun j => d i j ≠ 0

@[simp] lemma mem_ends {i j : V} : j ∈ ends d i ↔ d i j ≠ 0 := by simp [ends]

lemma Flow.ends_sub (hd : Flow x z c d) (i : V) : ends d i ⊆ fracRow z i :=
  fun j hj => mem_fracRow.mpr (by_contra fun hn => mem_ends.mp hj (hd.fixed i j hn))

private lemma handshake (hs : ∀ i j, d i j = d j i) (h0 : ∀ i, d i i = 0) :
    Even (∑ i, (ends d i).card) := by
  let f := Fintype.equivFin V
  let u := fun i j => if f i < f j ∧ d i j ≠ 0 then 1 else 0
  refine ⟨∑ i, ∑ j, u i j, ?_⟩
  conv_rhs => rhs; rw [sum_comm]
  simp only [ends, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (f i) (f j) with h | h | h
  · simp [u, h, not_lt.mpr h.le]
  · have := f.injective h
    subst j; simp [u, h0]
  · simp [u, h, not_lt.mpr h.le, hs j i]

lemma Flow.even_ends (hd : Flow x z c d) (hz : HalfOptimal x z) :
    Even (ends d c).card := by
  have he := handshake hd.symm (fun i => hd.fixed i i (by simp [hz.diagonal, Frac]))
  have hrest : Even (∑ i ∈ univ.erase c, (ends d i).card) := by
    apply even_sum
    intro i hi
    have hic := (mem_erase.mp hi).1
    have heq : (ends d i).card = ∑ j ∈ fracRow z i, if d i j ≠ 0 then 1 else 0 := by
      rw [← card_filter]
      congr 1
      ext j
      rw [mem_filter]
      exact ⟨fun h => ⟨hd.ends_sub i h, mem_ends.mp h⟩, fun h => mem_ends.mpr h.2⟩
    rw [heq, ← (hz.paired i).1, sum_biUnion (row_disjoint hz.toPenaltyOptimal i)]
    apply even_sum
    intro u hu
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (((hz.paired i).2 u hu).1)
    rw [id_eq, sum_pair hab, eq_neg_of_add_eq_zero_left (hd.pair i hic a b hab hu)]
    simp only [ne_eq, neg_eq_zero]
    exact ⟨_, rfl⟩
  rw [← sum_erase_add _ _ (mem_univ c), Nat.even_iff] at he
  rw [Nat.even_iff] at hrest ⊢
  omega

private def sign (r : ℝ) := if r < 0 then (-1 : ℝ) else if r = 0 then 0 else 1

private lemma sign_neg (r : ℝ) : sign (-r) = -sign r := by
  unfold sign; split_ifs <;> grind

private lemma sign_zero (r : ℝ) : sign r = 0 ↔ r = 0 := by
  unfold sign; split_ifs <;> grind

structure Arc (x z : V → V → ℝ) (c : V) (d : V → V → ℝ) : Prop extends Flow x z c d where
  signs : ∀ i j, d i j = 0 ∨ d i j = 1 ∨ d i j = -1
  two : (ends d c).card = 2

lemma arc_exists (hz : HalfOptimal x z) (hs : (rows x z c).card = 2) (a : V)
    (ha : a ∈ fracRow z c) : ∃ d, Arc x z c d ∧ d c a = 0 := by
  obtain ⟨d,hd,hda,hne⟩ := flow_exists hz hs a
  have hpos : (ends d c).Nonempty := by
    by_contra hn
    apply hne
    apply hd.vanish hz
    intro j
    exact by_contra fun hj => hn ⟨j,mem_ends.mpr hj⟩
  have ht := card_lt_card (show ends d c ⊂ fracRow z c from
    ⟨hd.ends_sub c, fun h => mem_ends.mp (h ha) hda⟩)
  have he := hd.even_ends hz
  rw [Nat.even_iff] at he
  have hq := all_slots hz.toPenaltyOptimal hz.diagonal c
  rw [hs] at hq
  have hp := card_pos.mpr hpos
  have ht' : (ends d c).card = 2 := by omega
  refine ⟨_, ⟨hd.map sign sign_neg, ?_, ?_⟩, (sign_zero _).mpr hda⟩
  · intro i j; unfold sign; split_ifs <;> simp
  · simpa [ends, sign_zero] using ht'

lemma arcs (hz : HalfOptimal x z) (hs : (rows x z c).card = 2) :
    ∃ d e, Arc x z c d ∧ Arc x z c e ∧
      (∀ i j, d i j = 0 ∨ e i j = 0) ∧ ends d c ∪ ends e c = fracRow z c := by
  have hc : (fracRow z c).card = 4 := by rw [← all_slots hz.toPenaltyOptimal hz.diagonal c, hs]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (fracRow z c).card by omega)
  obtain ⟨d,hd,_⟩ := arc_exists hz hs a ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (ends d c).card by rw [hd.two]; decide)
  obtain ⟨e,he,heb⟩ := arc_exists hz hs b (hd.ends_sub c hb)
  let f := fun i j => if e i j = 0 then 0 else d i j
  have hf : Flow x z c f := hd.inter he.toFlow
  have hz0 : f = 0 := by
    have hsub : ends f c ⊂ ends d c := by
      constructor
      · intro j hj
        apply mem_ends.mpr
        intro h
        exact mem_ends.mp hj (by simp [f,h])
      · intro h
        exact mem_ends.mp (h hb) (by simp [f,heb])
    have ht := card_lt_card hsub
    rw [hd.two] at ht
    have hfe := hf.even_ends hz
    rw [Nat.even_iff] at hfe
    have hzero : ends f c = ∅ := card_eq_zero.mp (by omega)
    apply hf.vanish hz
    intro j
    by_contra h
    have hj := mem_ends.mpr h
    rw [hzero] at hj
    exact notMem_empty _ hj
  have hde (i j : V) : d i j = 0 ∨ e i j = 0 := by
    have h := congrFun (congrFun hz0 i) j
    by_cases he : e i j = 0
    · exact .inr he
    · exact .inl (by simpa [f,he] using h)
  have hdis : Disjoint (ends d c) (ends e c) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (mem_ends.mp hj) ((hde c j).resolve_right (mem_ends.mp hj'))
  refine ⟨d,e,hd,he,hde,eq_of_subset_of_card_le (union_subset (hd.ends_sub c) (he.ends_sub c)) ?_⟩
  rw [card_union_of_disjoint hdis, hd.two, he.two, hc]


end
end Gap.Incidence
