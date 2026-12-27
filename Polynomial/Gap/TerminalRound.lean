import Gap.TerminalOrder

/-!
# Two-terminal rounding with a labelled auxiliary edge

The new label is none, with tail at the sink. It affects parity but
neither costs anything nor supplies any exit in the original graph.
-/
noncomputable section
namespace Gap
open Finset Labelled
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}

/-- A connected spanning multigraph whose only odd vertices are s and t. -/
structure OpenTour (G : SimpleGraph V) (s t : V) (m : V → V → ℕ) : Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  odd : ∀ i, Odd (deg m i) ↔ i = s ∨ i = t
  conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut m S

namespace Terminal

def aug (a : E → V) (t : V) : Option E → V
  | some e => a e
  | none => t

variable (a b : E → V) (s t : V)

omit [Fintype E] in
theorem noBridge_add (hb : noBridge a b) (f : V → ℕ)
    (hd : ∀ e, f (b e) < f (a e)) (hdown : ∀ v, v ≠ t → ∃ e, a e = v) :
    noBridge (aug a t) (aug b s) := by
  intro S e ha hz
  cases e with
  | some e =>
    obtain ⟨d, hne, hc⟩ := hb S e ha hz
    exact ⟨some d, fun he => hne (Option.some.inj he), hc⟩
  | none =>
    change t ∈ S at ha
    change s ∉ S at hz
    obtain ⟨v,hv,hm⟩ := exists_min_image Sᶜ f ⟨s,mem_compl.mpr hz⟩
    have ht : v ≠ t := ne_of_mem_of_not_mem ha (mem_compl.mp hv) |>.symm
    obtain ⟨e,rfl⟩ := hdown v ht
    have he : b e ∈ S := by
      by_contra h
      exact (hd e).not_ge (hm _ (mem_compl.mpr h))
    exact ⟨some e, by simp, by simp [aug, he, mem_compl.mp hv]⟩

omit [Fintype V] in
theorem card_inc (v : V) :
    (inc (aug a t) (aug b s) v).card =
      (if v = s ∨ v = t then 1 else 0) + (inc a b v).card := by
  simp only [inc, card_filter]
  rw [Fintype.sum_option]
  simp only [aug]
  congr 1
  split_ifs <;> grind

omit [Fintype V] in
theorem card_chosen (C : Option E → Bool) (v : V) :
    ((inc (aug a t) (aug b s) v).filter (fun e => C e)).card =
      (if C none ∧ (v = s ∨ v = t) then 1 else 0) +
        ((inc a b v).filter (fun e => C (some e))).card := by
  simp only [inc, filter_filter, card_filter]
  rw [Fintype.sum_option]
  simp only [aug]
  congr 1
  split_ifs <;> grind

omit [Fintype V] in
theorem card_exits (v : V) (ht : v ≠ t) :
    (exits (aug a t) v).card = (exits a v).card := by
  simp only [exits, card_filter]
  rw [Fintype.sum_option]
  rw [ite_eq_right (show aug a t none ≠ v from ht.symm), zero_add]
  rfl

theorem reserves (hloop : ∀ e, a e ≠ b e) (f : V → ℕ)
    (hd : ∀ e, f (b e) < f (a e)) (hs : (inc a b s).card ≤ 2)
    (hc : ∀ v, v ≠ t → (inc a b v).card ≤ 3)
    (hdown : ∀ v, v ≠ t → ∃ e, a e = v)
    (hup : ∀ v, v ≠ s → v ≠ t → ∃ e, b e = v) :
    ∃ R : E → Bool, (∑ e, price R e) ≤ 4 * ((Fintype.card V : ℝ) - 1) ∧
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
  refine ⟨R,?_,?_⟩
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

omit [Fintype V] [Fintype E] in
theorem copies_parity (R C : E → Bool) (S : Finset E) :
    Even (∑ e ∈ S, copies R C e) ↔ Even (S.filter fun e => C e).card := by
  have h : (∑ e ∈ S, copies R C e) =
      (S.filter fun e => C e).card + 2 * (S.filter fun e => ¬ C e ∧ R e).card := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases hc : C e <;> cases hr : R e <;> simp [copies,hc,hr]
  rw [h, Nat.even_add]
  simp

theorem realize (ha : ∀ e, G.Adj (a e) (b e)) (f : V → ℕ)
    (hd : ∀ e, f (b e) < f (a e)) (R : E → Bool)
    (hcov : ∀ v, v ≠ t → Covered (aug a t) (aug b s) (aug R false) v)
    (C : Option E → Bool)
    (hC : ∀ v, Even ((inc (aug a t) (aug b s) v).filter (fun e => C e)).card ∧
      ((inc (aug a t) (aug b s) v).card = 3 →
        ((inc (aug a t) (aug b s) v).filter (fun e => C e)).card = 2)) :
    let m := matrix a b (copies R (fun e => C (some e)))
    (C none = false → Tour G m) ∧ (C none = true → OpenTour G s t m) := by
  let M := copies R (fun e => C (some e))
  have hex (v : V) (hv : v ≠ t) : ∃ e, a e = v ∧ 0 < M e := by
    obtain ⟨e,he,hm⟩ := survives (aug a t) (aug b s) (aug R false) C v (hcov v hv) (hC v).2
    cases e with
    | none => exact (hv he.symm).elim
    | some e => exact ⟨e, he, hm⟩
  have hpar (v : V) : Even (∑ e ∈ inc a b v, M e) ↔ ¬(C none ∧ (v = s ∨ v = t)) := by
    have h := (hC v).1
    rw [card_chosen] at h
    unfold M
    rw [copies_parity]
    split at h
    · rename_i hyes
      rw [add_comm, Nat.even_add_one] at h
      simp [h,hyes]
    · rename_i hno
      rw [zero_add] at h
      simp [h,hno]
  constructor
  · intro hc
    exact matrix_tour a b M ha (fun v => (hpar v).mpr (by simp [hc])) t f hd hex
  · intro hc
    have hev (v) : Even (∑ e ∈ inc a b v, (M e + M e)) :=
      even_sum _ (fun e _ => ⟨M e, rfl⟩)
    have h2 := matrix_tour a b (fun e => M e + M e) ha hev t f hd (by
      intro v hv
      obtain ⟨e,he,hpos⟩ := hex v hv
      exact ⟨e,he,by omega⟩)
    have heq : matrix a b (fun e => M e + M e) = matrix a b M + matrix a b M := by
      funext i j
      simp only [matrix, Pi.add_apply, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      split_ifs <;> omega
    rw [heq] at h2
    refine ⟨matrix_symm a b M, ?_, ?_, ?_⟩
    · intro i j hij
      have := h2.supp i j hij
      simp only [Pi.add_apply] at this
      change matrix a b M i j = 0
      omega
    · intro v
      change Odd (deg (matrix a b M) v) ↔ _
      rw [← Nat.not_even_iff_odd, matrix_degree a b M (fun e => (ha e).ne), hpar]
      simp [hc]; tauto
    · intro S hs hp
      have := h2.conn S hs hp
      simp only [cut, Pi.add_apply, sum_add_distrib] at this
      change 0 < ∑ i ∈ S, ∑ j ∈ Sᶜ, matrix a b M i j
      omega

end Terminal
end Gap
