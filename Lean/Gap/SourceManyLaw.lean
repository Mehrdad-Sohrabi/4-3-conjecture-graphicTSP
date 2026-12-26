import Gap.SourceMany

/-! Reserving one outgoing edge when there is no pair. -/
noncomputable section
namespace Gap.Source.Many
open Finset Sum Labelled Links Terminal Circle.Stem Slots
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D}
variable (h : Many G L p a A B f)
include h

omit [Fintype X] [Fintype D] in
theorem price_bound :
    (∑ e, price (release (sole A) A a) e) ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  calc
    _ = ∑ v, ∑ e ∈ exits A v, price (release (sole A) A a) e :=
      (sum_fiberwise univ A _).symm
    _ ≤ ∑ v : V, (4 - (if v = p then 4 else (0 : ℝ)) - if v = a then 2 else 0) := by
      apply sum_le_sum
      intro v _
      by_cases hp : v = p
      · subst v; simp [h.sink,h.distinct.symm]
      by_cases ha : v = a
      · have hh : ∀ d ∈ exits A a, price (release (sole A) A a) d = 2 := by
          intro d hd
          simp [price,release,(mem_filter.mp hd).2]
        subst v
        rw [sum_congr rfl hh]
        norm_num [hp,h.second.2]
      obtain ⟨e,he⟩ := h.down v hp
      have hpos := card_pos.mpr (show (exits A v).Nonempty from
        ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩⟩)
      have := h.at_most_two v hp
      have hprice : ∀ d ∈ exits A v, price (release (sole A) A a) d =
          if (exits A v).card = 1 then (4 : ℝ) else 2 := by
        intro d hd'
        simp [sole,price,release,ha,(mem_filter.mp hd').2]
      rw [sum_congr rfl hprice]
      have ht : (exits A v).card = 1 ∨ (exits A v).card = 2 := by omega
      rcases ht with h'|h' <;> norm_num [hp,ha,h']
    _ = _ := by simp [sum_sub_distrib]; ring

omit [Fintype X] in
theorem usable (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (twoPairs A a) (extra A a d) C)
    (i : V) (hi : i ≠ p) (ht : i = a → C (inl d) = false) :
    ∃ e, A e = i ∧ 0 < copies (release (sole A) A a) (C ∘ inr) e := by
  have hm : inr i ∈ twoPairs (X:=X) A a ∨
      (i ≠ a ∧ ∃ e, A e = i ∧ sole A e = true) := by
    by_cases he : i = a
    · left; simp [twoPairs,he]
    obtain ⟨e,he'⟩ := h.down _ hi
    by_cases hh : (exits A i).card = 1
    · exact .inr ⟨he,e,he',by simp [sole,he',hh]⟩
    have hpos := card_pos.mpr (show (exits A i).Nonempty from
      ⟨e, mem_filter.mpr ⟨mem_univ _,he'⟩⟩)
    have := h.at_most_two i hi
    exact .inl (mem_insert_of_mem (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩))
  rcases hm with hm|⟨he,j,hj,hr⟩
  · obtain ⟨j,_,hx,hy⟩ := (hg _).2.2 hm
    cases j with
    | inl j =>
      simp [extra,marked] at hx
      grind
    | inr j =>
      simp [extra,marked] at hx
      exact ⟨j,hx,by simp [copies,hy]⟩
  exact ⟨j,hj,by cases hj' : C (inr j) <;> simp [copies,release,hj,he,hr,hj']⟩

theorem realize
    (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (twoPairs A a) (extra A a d) C) :
    TwoOutcome G L p a d (C ∘ inl) (matrix A B (copies (release (sole A) A a) (C ∘ inr))) := by
  refine ⟨matrix_symm _ _ _,?_,?_,?_,L.project A B C (fun i => (hg i).1),?_⟩
  · intro i j hn
    unfold matrix
    apply sum_eq_zero
    intro e _
    have := h.host e
    have := (h.host e).symm
    split_ifs <;> grind
  · intro S hS hp ht
    obtain ⟨i,hi,hmin⟩ := exists_min_image S f hS
    obtain ⟨e,rfl,he⟩ := h.usable C hg i (ne_of_mem_of_not_mem hi hp)
      (fun he => ht (he ▸ hi))
    have hb : B e ∉ S := fun hb => (h.desc e).not_ge (hmin _ hb)
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨_,hi,sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨_,mem_compl.mpr hb,matrix_uses _ _ _ e he⟩⟩
  · intro i
    have he := (hg (inr i)).1
    rw [L.inside,Nat.even_add] at he
    rw [matrix_degree _ _ _ h.loopless,Nat.even_add,copies_parity]
    exact he.symm
  intro x hx hdeg
  have hdeg' : (inc (L.tail A) (L.head B) (inl x)).card = 3 := by
    simpa [chosen,hdeg] using L.outside A B (fun _ => true) x hx
  rw [← L.outside A B C x hx]
  exact (hg _).2.1 (by simp [twoPairs,pairs]) hdeg'

theorem network (ha : Exit L a d) (e : D) : TwoLaw G L p a d e := by
  apply Program.install L A B (Uniform.reach h.connected) (twoPairs A a) (extra A a d)
    (by simp [twoPairs,pairs]) (h.expanded_loopless) (h.expanded_safe) (h.safe_pairs ha) (h.count ha)
  intro I inst w C _ h₂ h₃ h₄
  let U := fun i => C i ∘ (inr : E → D ⊕ E)
  let M := fun i => matrix A B (copies (release (sole A) A a) (U i))
  have hmean : (∑ i, w i * (3 * length (M i))) = ∑ j, price (release (sole A) A a) j := by
    simp only [M,matrix_length,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => mean_price w U h₂ (fun q => h₄ (inr q)) _ j
  refine ⟨M,
    fun i => h.realize _ (h₃ i),?_⟩
  have he := mean_reserved h₂ (h₄ (inl e))
  have hd : (∑ i, w i * ((C i (inl d)).toNat : ℝ)) = 2/3 := by
    refine Eq.trans ?_ (h₄ (inl d))
    exact sum_congr rfl fun i _ => by cases C i (inl d) <;> simp
  simp_rw [mul_left_comm (w _) 3,← mul_sum] at hmean he
  simp only [Function.comp_apply,mul_add,sum_add_distrib]
  linarith [h.price_bound]

end Gap.Source.Many
