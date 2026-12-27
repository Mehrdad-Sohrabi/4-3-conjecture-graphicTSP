import Gap.Lift
import Gap.Orient

/-! # Rounding with one or two descending exits (Section 5)
We pay for each labelled edge at its tail. A reserved edge receives two
copies when its parity bit is zero. All other edges are free in that case.
The theorem applies to any auxiliary graph that meets the exit test.
-/
open Finset
noncomputable section
namespace Gap.Labelled
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : SimpleGraph V} (a b : E → V)

def exits (v : V) : Finset E := univ.filter fun e => a e = v

def copies (R C : E → Bool) (e : E) : ℕ :=
  if C e then 1 else if R e then 2 else 0

omit [Fintype E] in
theorem copies_even (R C : E → Bool) (S : Finset E)
    (he : Even (S.filter fun e => C e).card) : Even (∑ e ∈ S, copies R C e) := by
  have h : (∑ e ∈ S, copies R C e) =
      (S.filter fun e => C e).card + 2 * (S.filter fun e => ¬ C e ∧ R e).card := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases hc : C e <;> cases hr : R e <;> simp [copies,hc,hr]
  rw [h]
  exact he.add (even_two_mul _)

def price (R : E → Bool) (e : E) : ℝ := if R e then 4 else 2

omit [Fintype E] in
theorem mean_price {I : Type} [Fintype I] (p : I → ℝ) (B : I → E → Bool)
    (hs : ∑ i, p i = 1) (hm : ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3)
    (R : E → Bool) (e : E) :
    (∑ i, p i * (3 * (copies R (B i) e : ℝ))) = price R e := by
  cases hr : R e
  · have h : (∑ i, p i * (3 * (copies R (B i) e : ℝ))) =
        3 * ∑ i, if B i e then p i else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      cases hb : B i e <;> simp [copies,hb,hr,mul_comm]
    rw [h,hm]
    norm_num [price,hr]
  · have h : (∑ i, p i * (3 * (copies R (B i) e : ℝ))) =
        6 * ∑ i, p i - 3 * ∑ i, if B i e then p i else 0 := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases hb : B i e <;> norm_num [copies,hb,hr] <;> ring
    rw [h,hm,hs]
    norm_num [price,hr]

/-- A reserved exit survives for every bit outcome. Any two exits at a
cubic vertex cannot both be absent. -/
def Covered (R : E → Bool) (v : V) : Prop :=
  (∃ e ∈ exits a v, R e) ∨ ((inc a b v).card = 3 ∧ 2 ≤ (exits a v).card)

omit [Fintype V] in
theorem survives (R C : E → Bool) (v : V) (hc : Covered a b R v)
    (h3 : (inc a b v).card = 3 → ((inc a b v).filter fun e => C e).card = 2) :
    ∃ e, a e = v ∧ 0 < copies R C e := by
  classical
  rcases hc with ⟨e,he,hr⟩ | ⟨hd,ho⟩
  · exact ⟨e,(mem_filter.mp he).2,by cases h : C e <;> simp [copies,h,hr]⟩
  · by_contra! h
    have hsub : exits a v ⊆ (inc a b v).filter (fun e => ¬ C e) := by
      intro e he
      have ha := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ha⟩,
        fun hb => by simpa [copies,hb] using h e ha⟩
    have := card_le_card hsub
    have := card_filter_add_card_filter_not (s:=inc a b v) (fun e => C e = true)
    have := h3 hd
    omega

/-- Rounding an acyclic system of reserved edges and free pairs. Price is
measured in thirds. The common distribution is never resampled by vertex. -/
theorem round (hb : noBridge a b) (ha : ∀ e, G.Adj (a e) (b e))
    (t : V) (f : V → ℕ) (hd : ∀ e, f (b e) < f (a e))
    (R : E → Bool) (hc : ∀ v, v ≠ t → Covered a b R v) :
    ∃ m, Tour G m ∧ 3 * length m ≤ ∑ e, price R e := by
  obtain ⟨I, inst, p, B, hp, hs, hB, hm⟩ := parity a b (fun e => (ha e).ne) hb
  have hn : (univ : Finset I).Nonempty := by
    by_contra! h
    simp [h] at hs
  let M := fun i => matrix a b (copies R (B i))
  have havg : ∑ i, p i * (3 * length (M i)) = ∑ e, price R e := by
    simp only [M, matrix_length, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => mean_price p B hs hm R e
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (M i)) hn
  refine ⟨M i, matrix_tour a b _ ha (fun v => copies_even R (B i) _ (hB i v).1) t f hd
    (fun v hv => survives a b R (B i) v (hc v hv) (hB i v).2), ?_⟩
  calc
    _ = (∑ j, p j) * (3 * length (M i)) := by rw [hs, one_mul]
    _ ≤ ∑ j, p j * (3 * length (M j)) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hp j)
    _ = _ := havg

/-- The root has no outgoing charge. A bipolar ordering gives at
most two exits away from the source. At the source allow three units
of 2/3 (or one edge of each price). -/
theorem subcubic_round (hb : noBridge a b) (ha : ∀ e, G.Adj (a e) (b e))
    (s t : V) (f : V → ℕ) (hst : s ≠ t) (hd : ∀ e, f (b e) < f (a e))
    (hc : ∀ v, v ≠ t → (inc a b v).card ≤ 3)
    (hdown : ∀ v, v ≠ t → ∃ e, a e = v)
    (hup : ∀ v, v ≠ s → ∃ e, b e = v) :
    ∃ m, Tour G m ∧ 3 * length m ≤ 4 * (Fintype.card V : ℝ) - 2 := by
  classical
  have root : exits a t = ∅ := by
    obtain ⟨v,_,hv⟩ := exists_min_image univ f ⟨t,mem_univ _⟩
    have ht : v = t := by
      by_contra hn
      obtain ⟨e,rfl⟩ := hdown _ hn
      exact (hd e).not_ge (hv _ (mem_univ _))
    subst v
    apply eq_empty_of_forall_notMem
    intro e he
    have he' := (mem_filter.mp he).2
    exact (hd e).not_ge (he'.symm ▸ hv (b e) (mem_univ _))
  have sub (v : V) : exits a v ⊆ inc a b v :=
    fun _ he => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp he).2⟩
  have strict (v : V) (h : v ≠ s) : (exits a v).card < (inc a b v).card := by
    obtain ⟨e,rfl⟩ := hup _ h
    exact card_lt_card ⟨sub _, fun hh => (ha e).ne
      (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ e, Or.inr rfl⟩))).2⟩
  let budget (v : V) : ℝ := 4 + (if v = s then 2 else 0) - (if v = t then 4 else 0)
  have localR (v : V) : ∃ R : E → Bool, (v ≠ t → Covered a b R v) ∧
      (∑ e ∈ exits a v, price R e) ≤ budget v := by
    by_cases ht : v = t
    · subst v
      exact ⟨fun _ => false,by simp,by simp [root,budget,Ne.symm hst]⟩
    have hc' := hc v ht
    have hl := card_le_card (sub v)
    by_cases h : (inc a b v).card = 3 ∧ 2 ≤ (exits a v).card
    · refine ⟨fun _ => false,fun _ => Or.inr h,?_⟩
      by_cases hv : v = s
      · simp [budget,hv,price,hst]
        subst v
        norm_cast
        omega
      · have := strict v hv
        simp [budget,hv,ht,price]
        norm_cast
        omega
    · obtain ⟨e,he⟩ := hdown _ ht
      have hm : e ∈ exits a v := mem_filter.mpr ⟨mem_univ _,he⟩
      let R : E → Bool := fun d => decide (d = e)
      refine ⟨R,fun _ => Or.inl ⟨e,hm,by simp [R]⟩,?_⟩
      have price_eq (d : E) : price R d = 2 + if d = e then 2 else 0 := by
        by_cases hde : d = e <;> norm_num [R,price,hde]
      simp only [price_eq, sum_add_distrib, sum_const, nsmul_eq_mul,
        sum_ite_eq', hm, ite_true, budget, ht, ite_false, sub_zero]
      by_cases hv : v = s
      · rw [show (if v = s then (2 : ℝ) else 0) = 2 from by simp [hv]]
        norm_cast
        omega
      · have := strict v hv
        simp only [hv,ite_false]
        norm_cast
        omega
  choose R hcov hcost using localR
  let res := fun e => R (a e) e
  have hc' (v : V) (hv : v ≠ t) : Covered a b res v := by
    rcases hcov v hv with ⟨e,he,hr⟩ | h
    · exact Or.inl ⟨e,he,by simpa only [res,(mem_filter.mp he).2]⟩
    · exact Or.inr h
  obtain ⟨m,hm,hle⟩ := round a b hb ha t f hd res hc'
  refine ⟨m,hm,hle.trans ?_⟩
  calc
    _ = ∑ v, ∑ e ∈ exits a v, price res e := (sum_fiberwise univ a _).symm
    _ ≤ ∑ v, budget v := by
      refine sum_le_sum fun v _ => le_trans (le_of_eq ?_) (hcost v)
      exact sum_congr rfl fun e he => by simp only [price,res,(mem_filter.mp he).2]
    _ = _ := by simp [budget,sum_add_distrib,sum_sub_distrib]; ring

end Gap.Labelled

namespace Gap
theorem oneHigh_block {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 4 ≤ Fintype.card V) (hG : TwoConnected G) (hc : OneHigh G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) - 2 := by
  obtain ⟨E,inst,a,b,s,t,f,hst,hb,ha,hd,hc',hdown,hup⟩ := exists_orient hn hG hc
  exact Labelled.subcubic_round a b hb ha s t f hst hd hc' hdown hup
theorem subcubic_block {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 4 ≤ Fintype.card V) (hG : TwoConnected G) (hc : Subcubic G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) - 2 :=
  oneHigh_block G hn hG hc.oneHigh
end Gap
