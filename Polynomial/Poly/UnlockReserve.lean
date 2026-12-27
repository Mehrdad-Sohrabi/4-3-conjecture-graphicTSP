import Gap.TerminalRound
namespace Poly.Unlock
open Gap Gap.Labelled Gap.Terminal Finset
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (a b : E → V) (s t : V)
theorem reserve_formula (hloop : ∀ e, a e ≠ b e) (f : V → ℕ)
    (hd : ∀ e, f (b e) < f (a e)) (hs : (inc a b s).card ≤ 2)
    (hc : ∀ v, v ≠ t → (inc a b v).card ≤ 3)
    (hdown : ∀ v, v ≠ t → ∃ e, a e = v)
    (hup : ∀ v, v ≠ s → v ≠ t → ∃ e, b e = v) :
    let R : E → Bool := fun e => decide ((exits a (a e)).card = 1);
     (∑ e, price R e) ≤ 4 * ((Fintype.card V : ℝ) - 1) ∧
      ∀ v, v ≠ t → Covered (aug a t) (aug b s) (aug R false) v := by
  classical
  let R := fun e => decide ((exits a (a e)).card = 1)
  have at_t : exits a t = ∅ := by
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
  have info (v : V) (hvt : v ≠ t) :
      1 ≤ (exits a v).card ∧
      (exits a v).card < (inc (aug a t) (aug b s) v).card ∧
      (inc (aug a t) (aug b s) v).card ≤ 3 := by
    have hsub : exits a v ⊆ inc a b v :=
      fun _ he => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp he).2⟩
    obtain ⟨e,he⟩ := hdown _ hvt
    refine ⟨card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩⟩,?_⟩
    rw [card_inc]
    by_cases hv : v = s
    · subst s
      rw [ite_eq_left (Or.inl rfl)]
      have := card_le_card hsub
      omega
    · rw [ite_eq_right (not_or.mpr ⟨hv,hvt⟩), zero_add]
      refine ⟨card_lt_card ⟨hsub,?_⟩, hc _ hvt⟩
      obtain ⟨d,hd'⟩ := hup v hv hvt
      intro heq
      have ha : a d = v := (mem_filter.mp (heq
        (mem_filter.mpr ⟨mem_univ _,Or.inr hd'⟩))).2
      exact hloop _ (ha.trans hd'.symm)
  refine ⟨?_,?_⟩
  · calc
      _ = ∑ v, ∑ e ∈ exits a v, price R e := (sum_fiberwise univ a _).symm
      _ ≤ ∑ v : V, (4 - if v = t then 4 else (0 : ℝ)) := by
        apply sum_le_sum
        intro v _
        by_cases hv : v = t
        · simp [hv,at_t]
        have h := info v hv
        have e : (exits a v).card = 1 ∨ (exits a v).card = 2 := by omega
        have hprice : ∀ d ∈ exits a v, price R d =
            if (exits a v).card = 1 then (4 : ℝ) else 2 := by
          intro d hd'
          simp [R,price,(mem_filter.mp hd').2]
        rw [sum_congr rfl hprice]
        rcases e with h'|h' <;> norm_num [hv,h']
      _ = _ := by simp [sum_sub_distrib]; ring
  · intro v hv
    have h := info v hv
    by_cases h1 : (exits a v).card = 1
    · obtain ⟨e,he⟩ := hdown v hv
      exact .inl ⟨some e, mem_filter.mpr ⟨mem_univ _, he⟩, by simp [aug,R,he,h1]⟩
    · exact .inr ⟨by omega, by rw [card_exits _ _ _ hv]; omega⟩

end Poly.Unlock
