import Poly.OuterDirectSwitch
import Gap.EarArm

/-! # The ordinary circuit witnesses have the programmed edge parities -/

namespace Poly.Outer.Direct
open Finset Gap Gap.Labelled Gap.Accounts Gap.Assembly
open scoped Classical
variable {E I : Type} [DecidableEq E] [Fintype I] {J : Finset E}

omit [DecidableEq E] in
theorem circuit_bits (hJ : 4 ≤ J.card) (p : I → ℝ) (B : I → E → Bool)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ e ∈ J, (∑ i, if B i e then p i else 0) = 2/3) :
    ∃ W : I → E → ℕ, (∀ i, Toggle J (B i) (W i)) ∧
      (∀ i e, e ∈ J → Even (W i e + if swap (fun _ => J) (B i) e then 1 else 0)) ∧
      ∑ i, p i * (3 * ∑ e ∈ J, (W i e : ℝ)) ≤ 4 * ((J.card : ℝ) - 1) := by
  let F : ↥J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
  let U (i : I) (e : Fin J.card) := B i (F.symm e).val
  let W (i : I) (e : E) := if he : e ∈ J then Gap.Circle.ordinary (U i) (F ⟨e,he⟩) else 0
  have eq (i : I) (e : E) (he : e ∈ J) : W i e = Gap.Circle.ordinary (U i) (F ⟨e,he⟩) :=
    dite_eq_left he
  have hz (i : I) : (Gap.Circle.zeros (U i)).card = (J.filter fun e => ¬B i e).card := by
    refine card_bij (fun e _ => (F.symm e).val) ?_ ?_ ?_
    · intro e he
      exact mem_filter.mpr ⟨(F.symm e).property,(mem_filter.mp he).2⟩
    · exact fun _ _ _ _ he => F.symm.injective (Subtype.ext he)
    intro e he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    exact ⟨F ⟨e,he⟩,by simp [Gap.Circle.zeros,U,hb],by simp⟩
  have hw (i : I) (e : E) (he : e ∈ J) :
      Even (W i e + if swap (fun _ => J) (B i) e then 1 else 0) := by
    have hu : U i (F ⟨e,he⟩) = B i e := by simp [U]
    rw [eq _ _ he,Gap.Circle.ordinary,Gap.Circle.select,hz,swap]
    split <;> simp only [Gap.Circle.use,mem_compl,Gap.Circle.zeros,mem_filter,mem_univ,true_and,hu]
      <;> cases B i e <;> simp <;> split <;> decide
  refine ⟨W,?_,hw,?_⟩
  · intro i
    constructor
    · intro e he d hd h₁ h₂
      rw [eq _ _ he,Gap.Circle.ordinary,Gap.Circle.use_zero (Gap.Circle.takeOne_sub _)] at h₁
      rw [eq _ _ hd,Gap.Circle.ordinary,Gap.Circle.use_zero (Gap.Circle.takeOne_sub _)] at h₂
      exact congrArg Subtype.val (F.injective (card_le_one.mp (Gap.Circle.takeOne_le _) _ h₁ _ h₂))
    by_cases h : 2 * (J.filter fun e => ¬B i e).card ≤ J.card
    · refine ⟨0,fun e he => ?_⟩
      simpa only [swap,ite_eq_left h,add_zero] using hw i e he
    refine ⟨1,fun e he => ?_⟩
    have hh := hw i e he
    rw [swap,ite_eq_right h] at hh
    cases hb : B i e <;> simp [hb,Nat.even_iff] at hh ⊢ <;> omega
  have hsum (i : I) : (∑ e ∈ J, (W i e : ℝ)) =
      length (Gap.Circle.physical (Gap.Circle.ordinary (U i))) := by
    rw [Gap.Circle.physical,matrix_length,← F.sum_comp]
    exact (sum_attach J (fun e => (W i e : ℝ))).symm.trans
      (sum_congr (by simp) fun e _ => by rw [eq i _ e.property])
  have hc := (Gap.Circle.ordinary_law (p:=p) (B:=U) hJ hp hs (fun e => hm _ (F.symm e).property)).2
  simp_rw [hsum,mul_left_comm (p _) (3 : ℝ)]
  rw [← mul_sum]
  linarith

end Poly.Outer.Direct
