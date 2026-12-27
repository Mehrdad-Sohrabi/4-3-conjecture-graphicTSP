import Gap.Terminal

/-! # The labelled hub for the three-terminal inequality in Section 8

The new vertex is none. Each of the three new labels goes from the hub
to its designated terminal. No spoke counts as a descending exit.
-/
namespace Gap.Terminal.Hub
open Finset Labelled
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
variable (a b : E → V) (s r t : V)

def src : E ⊕ Fin 3 → Option V := Sum.elim (some ∘ a) (fun _ => none)
def dst : E ⊕ Fin 3 → Option V := Sum.elim (some ∘ b) (some ∘ ![s,r,t])

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem loopless (h : ∀ e, a e ≠ b e) (e : E ⊕ Fin 3) : src a e ≠ dst b s r t e := by
  cases e with
  | inl e => exact fun he => h e (Option.some.inj he)
  | inr k => simp [src,dst]

omit [Fintype E] [Fintype V] [DecidableEq V] in
private theorem real_cross (f : V → ℕ) (hd : ∀ e, f (b e) < f (a e))
    (hdown : ∀ v, v ≠ t → ∃ e, a e = v) (S : Finset V) (hn : S.Nonempty) (ht : t ∉ S) :
    ∃ e, a e ∈ S ∧ b e ∉ S := by
  obtain ⟨v,hv,hm⟩ := exists_min_image S f hn
  obtain ⟨e,rfl⟩ := hdown v (ne_of_mem_of_not_mem hv ht)
  exact ⟨e,hv,fun h => (hd e).not_ge (hm _ h)⟩

omit [Fintype E] in
theorem noBridge_add (hb : noBridge a b) (f : V → ℕ)
    (hd : ∀ e, f (b e) < f (a e)) (hdown : ∀ v, v ≠ t → ∃ e, a e = v) :
    noBridge (src a) (dst b s r t) := by
  intro S e ha hz
  let U := univ.filter fun i : V => some i ∈ S
  have mem (v : V) : v ∈ U ↔ some v ∈ S := by simp [U]
  cases e with
  | inl e =>
    obtain ⟨d, hne, hc⟩ := hb U e ((mem _).mpr ha) (fun h => hz ((mem _).mp h))
    refine ⟨.inl d, fun he => hne (Sum.inl.inj he), ?_⟩
    change some (a d) ∈ S ↔ some (b d) ∉ S
    simpa only [mem] using hc
  | inr k =>
    let q := ![s,r,t]
    change none ∈ S at ha
    change some (q k) ∉ S at hz
    by_cases hu : U.Nonempty
    · by_cases ht : t ∈ U
      · have hn : Uᶜ.Nonempty := ⟨q k,mem_compl.mpr (mt (mem _).mp hz)⟩
        obtain ⟨d,h₁,h₂⟩ := real_cross a b t f hd hdown Uᶜ hn (by simp [ht])
        have h₃ := mt (mem _).mpr (mem_compl.mp h₁)
        have h₄ : some (b d) ∈ S := (mem _).mp (by simpa using h₂)
        exact ⟨.inl d,by simp,by simp [src,dst,h₃,h₄]⟩
      · obtain ⟨d,h₁,h₂⟩ := real_cross a b t f hd hdown U hu ht
        exact ⟨.inl d,by simp,iff_of_true ((mem _).mp h₁) (mt (mem _).mpr h₂)⟩
    · obtain ⟨j,hj⟩ := exists_ne k
      have hh : some (q j) ∉ S := fun h => hu ⟨q j,(mem _).mpr h⟩
      exact ⟨.inr j,fun h => hj (Sum.inr.inj h),iff_of_true ha hh⟩

omit [Fintype V] in
theorem incidence (v : V) :
    (inc (src a) (dst b s r t) (some v)).card = (inc a b v).card +
      ((if s = v then 1 else 0) + (if r = v then 1 else 0) + (if t = v then 1 else 0)) := by
  simp only [inc,card_filter]
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  simp [src,dst]

omit [Fintype V] in
theorem chosen (C : E ⊕ Fin 3 → Bool) (v : V) :
    ((inc (src a) (dst b s r t) (some v)).filter (fun e => C e)).card =
      ((inc a b v).filter (fun e => C (.inl e))).card +
      ((if s = v ∧ C (.inr 0) then 1 else 0) + (if r = v ∧ C (.inr 1) then 1 else 0) +
        (if t = v ∧ C (.inr 2) then 1 else 0)) := by
  simp only [inc,filter_filter,card_filter]
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  simp [src,dst]

omit [Fintype V] in
theorem at_hub (C : E ⊕ Fin 3 → Bool)
    (hc : (inc (src a) (dst b s r t) none).card = 3 →
      ((inc (src a) (dst b s r t) none).filter (fun e => C e)).card = 2) :
    (if C (.inr 0) then 1 else 0) + (if C (.inr 1) then 1 else 0) +
      (if C (.inr 2) then 1 else 0) = 2 := by
  simp only [inc, filter_filter, card_filter] at hc
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_three] at hc
  simpa [src,dst] using hc

omit [Fintype V] in
theorem covered (R : E → Bool) (hsr : s ≠ r) (hr : (inc a b r).card ≤ 2) {v : V}
    (ht : v ≠ t) (hc : Covered (aug a t) (aug b s) (aug R false) v) :
    Covered (src a) (dst b s r t) (Sum.elim R (fun _ => false)) (some v) := by
  rcases hc with ⟨e,he,he'⟩|⟨hc,ho⟩
  · have h := (mem_filter.mp he).2
    cases e with
    | none => exact (ht h.symm).elim
    | some e =>
      exact .inl ⟨.inl e, mem_filter.mpr ⟨mem_univ _, congrArg some (show a e = v from h)⟩, he'⟩
  · right
    rw [card_inc] at hc
    rw [card_exits _ _ _ ht] at ho
    constructor
    · rw [incidence]
      by_cases hs : v = s
      · subst v
        simpa [hsr.symm,ht.symm,add_comm] using hc
      · have h : (inc a b v).card = 3 := by simpa [ht,hs] using hc
        have hv : r ≠ v := by intro he; rw [he] at hr; omega
        simp [h,hv,Ne.symm hs,ht.symm]
    · apply le_trans ho
      apply card_le_card_of_injOn (fun e : E => Sum.inl e)
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, congrArg some (mem_filter.mp he).2⟩
      · exact fun _ _ _ _ h => Sum.inl.inj h

end
end Gap.Terminal.Hub
