import Gap.AccountsBudget
import Gap.Circle

/-! # The ordinary cycle rule on an arbitrary set of physical labels

The orientation has no effect on the rule. Number the internal labels
in any order and transport the ordinary bit rule. Parity only needs
even degrees. Connectivity needs the freedom to omit any one edge. -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {I : Type} [Fintype I] {J : Finset E}

def Toggle (J : Finset E) (C : E → Bool) (w : E → ℕ) : Prop :=
  (∀ e ∈ J, ∀ d ∈ J, w e = 0 → w d = 0 → e = d) ∧
  ∃ z : ℕ, ∀ e ∈ J, Even (w e + (if C e then 1 else 0) + z)

omit [Fintype E] [DecidableEq E] in
theorem cycle_bits (hJ : 4 ≤ J.card) (p : I → ℝ) (B : I → E → Bool)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ e ∈ J, (∑ i, if B i e then p i else 0) = 2/3) :
    ∃ W : I → E → ℕ, (∀ i, Toggle J (B i) (W i)) ∧
      ∑ i, p i * (3 * ∑ e ∈ J, (W i e : ℝ)) ≤ 4 * ((J.card : ℝ) - 1) := by
  let F : ↥J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
  let U (i : I) (e : Fin J.card) := B i (F.symm e).val
  let W (i : I) (e : E) := if he : e ∈ J then Circle.ordinary (U i) (F ⟨e,he⟩) else 0
  have eq (i : I) (e : E) (he : e ∈ J) : W i e = Circle.ordinary (U i) (F ⟨e,he⟩) :=
    dite_eq_left he
  refine ⟨W,?_,?_⟩
  · intro i
    constructor
    · intro e he d hd h₁ h₂
      rw [eq _ _ he,Circle.ordinary,Circle.use_zero (Circle.takeOne_sub _)] at h₁
      rw [eq _ _ hd,Circle.ordinary,Circle.use_zero (Circle.takeOne_sub _)] at h₂
      exact congrArg Subtype.val (F.injective (card_le_one.mp (Circle.takeOne_le _) _ h₁ _ h₂))
    by_cases h : 2 * (Circle.zeros (U i)).card ≤ J.card
    · refine ⟨0,?_⟩
      intro e he
      have hw : U i (F ⟨e,he⟩) = B i e := by simp [U]
      rw [eq _ _ he,Circle.ordinary,Circle.select,ite_eq_left h,Circle.use]
      simp only [Circle.zeros,mem_filter,mem_univ,true_and,hw]
      exact (show ∀ (b : Bool) (X : Prop) [Decidable X], Even ((if ¬b then (if X then 0 else 2) else 1) + (if b then 1 else 0) + 0) from by intro b X inst; by_cases h : X <;> cases b <;> simp [h]) (B i e) _
    · refine ⟨1,?_⟩
      intro e he
      have hw : U i (F ⟨e,he⟩) = B i e := by simp [U]
      rw [eq _ _ he,Circle.ordinary,Circle.select,ite_eq_right h,Circle.use]
      simp only [mem_compl,Circle.zeros,mem_filter,mem_univ,true_and,hw]
      exact (show ∀ (b : Bool) (X : Prop) [Decidable X], Even ((if ¬¬b then (if X then 0 else 2) else 1) + (if b then 1 else 0) + 1) from by intro b X inst; by_cases h : X <;> cases b <;> simp [h]; decide) (B i e) _
  have hsum (i : I) : (∑ e ∈ J, (W i e : ℝ)) =
      length (Circle.physical (Circle.ordinary (U i))) := by
    rw [Circle.physical,matrix_length,← F.sum_comp]
    exact (sum_attach J (fun e => (W i e : ℝ))).symm.trans
      (sum_congr (by simp) fun e _ => by rw [eq i _ e.property])
  have hc := (Circle.ordinary_law (p:=p) (B:=U) hJ hp hs (fun e => hm _ (F.symm e).property)).2
  simp_rw [hsum,mul_left_comm (p _) (3 : ℝ)]
  rw [← mul_sum]
  linarith

def internals (a b : E → V) (S : Finset V) :=
  univ.filter fun e => a e ∈ S ∧ b e ∈ S

omit [Fintype V] [DecidableEq E] in
lemma internal_count (hl : ∀ e, a e ≠ b e)
    (hd : ∀ v ∈ S, (Missing.inner a b S v).card = 2) :
    (internals a b S).card = S.card := by
  have hh : ∑ v ∈ S, (Missing.inner a b S v).card = ∑ _e ∈ internals a b S, 2 := by
    simp only [Missing.inner,inc,filter_filter,internals,card_filter,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases hx : a e ∈ S ∧ b e ∈ S
    · simp only [hx,and_true,ite_true]
      rw [← card_filter,show S.filter (fun v => a e = v ∨ b e = v) = {a e,b e} from ?_,card_pair (hl e)]
      ext v
      simp only [mem_filter,mem_insert,mem_singleton]
      grind
    simp [hx]
  rw [sum_congr rfl hd] at hh
  simp at hh
  omega

def cycleCount (a b : E → V) (S : Finset V) (W : E → ℕ) (r C : E → Bool) (e : E) :=
  (if e ∈ internals a b S then W e else 0) +
  (if e ∈ outgoing a b S then copies r C e else 0)

variable {W : E → ℕ} {r C : E → Bool}
theorem cycle_parity (hl : ∀ e, a e ≠ b e)
    (hd : ∀ v ∈ S, (Missing.inner a b S v).card = 2)
    (ht : Toggle (internals a b S) C W) (v : V) :
    Even (deg (matrix a b (cycleCount a b S W r C)) v + bill a b S C v) := by
  obtain ⟨z,hz⟩ := ht.2
  have he : Even (∑ e ∈ inc a b v, if e ∈ internals a b S then z else 0) := by
    rw [← sum_filter,show (inc a b v).filter (fun e => e ∈ internals a b S) =
        Missing.inner a b S v by ext; simp [internals,Missing.inner],sum_const,smul_eq_mul]
    by_cases hv : v ∈ S
    · simp [hd _ hv]
    have he : Missing.inner a b S v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e hh
      simp only [Missing.inner,inc,mem_filter] at hh
      grind
    simp [he]
  rw [matrix_degree _ _ _ hl,bill,card_filter]
  suffices hh : Even ((∑ e ∈ inc a b v, cycleCount a b S W r C e) +
      (∑ e ∈ inc a b v, if a e ∈ S ∧ C e then 1 else 0) +
      ∑ e ∈ inc a b v, if e ∈ internals a b S then z else 0) from (Nat.even_add.mp hh).mpr he
  rw [← sum_add_distrib,← sum_add_distrib]
  apply even_sum
  intro e _
  by_cases ha : a e ∈ S
  · by_cases hb : b e ∈ S
    · simpa [cycleCount,internals,outgoing,ha,hb] using
        hz e (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
    cases hx : C e <;> cases hy : r e <;> simp [cycleCount,internals,outgoing,ha,hb,copies,hx,hy]
  simp [cycleCount,internals,outgoing,ha]

theorem cycle_price {p : I → ℝ} {B : I → E → Bool} (law : SiteLaw a b S p B)
    (U : I → E → ℕ) (r : E → Bool) :
    (∑ i, p i * (3 * length (matrix a b (cycleCount a b S (U i) r (B i))))) =
      (∑ i, p i * (3 * ∑ e ∈ internals a b S, (U i e : ℝ))) +
        ∑ e ∈ outgoing a b S, price r e := by
  have h (i : I) : length (matrix a b (cycleCount a b S (U i) r (B i))) =
      (∑ e ∈ internals a b S, (U i e : ℝ)) + ∑ e ∈ outgoing a b S, (copies r (B i) e : ℝ) := by
    rw [matrix_length,internals,outgoing,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp [cycleCount,internals,outgoing]
  simp_rw [h,mul_add]
  rw [sum_add_distrib]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e he => mean_direct p B law.prob r e (law.marginal e (mem_filter.mp he).2.1)

end
end Gap.Accounts
