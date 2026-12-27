import Poly.UnlockPatchesMasks
import Poly.OuterValid
namespace Poly.Unlock.RedTwin
open Gap Gap.Labelled Gap.Terminal Finset
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (a b : E → V) (s t : V)
theorem reserve_formula (hloop : ∀ e, a e ≠ b e) (f : V → ℕ)
    (hd : ∀ e, f (b e) < f (a e)) (hs : (inc a b s).card = 3) (hne : s ≠ t)
    (hc : ∀ v, v ≠ t → (inc a b v).card ≤ 3)
    (hdown : ∀ v, v ≠ t → ∃ e, a e = v)
    (hup : ∀ v, v ≠ s → ∃ e, b e = v) :
    let R : E → Bool := fun e => decide ((exits a (a e)).card = 1);
     (∀ v, ∑ e ∈ exits a v, price R e = 4 + (if v = s then 2 else 0) -
        (if v = t then 4 else 0)) ∧
      (∀ e, b e ≠ s) ∧
      ∀ v, v ≠ t → v ≠ s → Covered (aug a t) (aug b s) (aug R false) v := by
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
  have info (v : V) (hvt : v ≠ t) (hv : v ≠ s) :
      1 ≤ (exits a v).card ∧
      (exits a v).card < (inc (aug a t) (aug b s) v).card ∧
      (inc (aug a t) (aug b s) v).card ≤ 3 := by
    have hsub : exits a v ⊆ inc a b v :=
      fun _ he => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp he).2⟩
    obtain ⟨e,he⟩ := hdown _ hvt
    refine ⟨card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩⟩,?_⟩
    rw [card_inc]
    · rw [ite_eq_right (not_or.mpr ⟨hv,hvt⟩), zero_add]
      refine ⟨card_lt_card ⟨hsub,?_⟩, hc _ hvt⟩
      obtain ⟨d,hd'⟩ := hup v hv
      intro heq
      have ha : a d = v := (mem_filter.mp (heq
        (mem_filter.mpr ⟨mem_univ _,Or.inr hd'⟩))).2
      exact hloop _ (ha.trans hd'.symm)
  have none : ∀ e, b e ≠ s := by
    obtain ⟨v,_,hv⟩ := exists_max_image univ f ⟨s,mem_univ _⟩
    have he : v = s := by
      by_contra hn
      obtain ⟨e,rfl⟩ := hup _ hn
      exact (hd e).not_ge (hv _ (mem_univ _))
    subst v
    intro e he
    exact (hd e).not_ge (he.symm ▸ hv (a e) (mem_univ _))
  refine ⟨?_,none,?_⟩
  · intro v
    by_cases hv : v = t
    · subst v
      norm_num [hne.symm, at_t]
    have hprice : ∀ d ∈ exits a v, price R d =
        if (exits a v).card = 1 then (4 : ℝ) else 2 := by
      intro d hd'
      simp [R,price,(mem_filter.mp hd').2]
    rw [sum_congr rfl hprice]
    by_cases hw : v = s
    · subst v
      have h : exits a s = inc a b s := by ext e; simp [exits,inc,none]
      norm_num [h,hs,hne]
    have hi := info v hv hw
    have e : (exits a v).card = 1 ∨ (exits a v).card = 2 := by omega
    rcases e with h'|h' <;> norm_num [hv,hw,h']
  · intro v hv hw
    have h := info v hv hw
    by_cases h1 : (exits a v).card = 1
    · obtain ⟨e,he⟩ := hdown v hv
      exact .inl ⟨some e, mem_filter.mpr ⟨mem_univ _, he⟩, by simp [aug,R,he,h1]⟩
    · exact .inr ⟨by omega, by rw [card_exits _ _ _ hv]; omega⟩


variable {G : SimpleGraph V}
theorem realize (ha : ∀ e, G.Adj (a e) (b e)) (f : V → ℕ)
    (hd : ∀ e, f (b e) < f (a e)) (R : E → Bool)
    (hcov : ∀ v, v ≠ t → v ≠ s → Covered (aug a t) (aug b s) (aug R false) v)
    (C : Option E → Bool) (hit : ∃ e, a e = s ∧ C (some e) = true)
    (hC : ∀ v, Even ((inc (aug a t) (aug b s) v).filter (fun e => C e)).card ∧
      ((inc (aug a t) (aug b s) v).card = 3 →
        ((inc (aug a t) (aug b s) v).filter (fun e => C e)).card = 2)) :
    let m := matrix a b (copies R (fun e => C (some e)))
    (C none = false → Tour G m) ∧ (C none = true → OpenTour G s t m) := by
  let M := copies R (fun e => C (some e))
  have hex (v : V) (hv : v ≠ t) : ∃ e, a e = v ∧ 0 < M e := by
    by_cases he : v = s
    · obtain ⟨e,h,hc⟩ := hit
      exact ⟨e, h.trans he.symm, by simp [M,copies,hc]⟩
    obtain ⟨e,he,hm⟩ := survives (aug a t) (aug b s) (aug R false) C v (hcov v hv he) (hC v).2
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

end Poly.Unlock.RedTwin
