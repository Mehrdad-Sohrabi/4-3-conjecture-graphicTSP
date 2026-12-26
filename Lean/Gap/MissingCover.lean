import Gap.MissingGate

/-! # Root connectivity and the charge of a ring member

Connect the local realization to the per-member credit of the cover.
The matrix at a root with no exits is internally connected. -/

namespace Gap.Missing
open Finset Labelled Contraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
variable {G : SimpleGraph V} {a b : E → V} {S R H : Finset V} {P : V → Finset E}

omit [Fintype V] in
private theorem internal {A : Schedule G a b P S R H} (h : outgoing a b S = ∅)
    (B : E → Bool) {i j : V} (he : 0 < A.matrix B i j) : i ∈ S ∧ j ∈ S := by
  by_contra hn
  apply he.ne'
  apply sum_eq_zero
  intro e _
  by_cases hx : A.actual e
  · have hs := (of_decide_eq_true hx).1
    have ht : b e ∈ S := by
      by_contra h'
      have hg : e ∈ outgoing a b S := mem_filter.mpr ⟨mem_univ _,hs,h'⟩
      rw [h] at hg
      contradiction
    split_ifs <;> grind
  · simp [Schedule.count,hx]

theorem root_connected {r : V} {A : Schedule G a b P S {r} H} {B : E → Bool}
    (h : A.Realized B) (hn : outgoing a b S = ∅)
    (hp : ∀ e, a e ∈ S → A.paid e = false)
    (T : Finset V) (hs : T ⊂ S) (ht : T.Nonempty) :
    ∃ i ∈ T, ∃ j ∈ S \ T, 0 < A.matrix B i j := by
  have step (U : Finset V) (hu : U ⊆ S) (hne : U.Nonempty) (hr : r ∉ U) :
      ∃ i ∈ U, ∃ j ∈ S \ U, 0 < A.matrix B i j := by
    obtain ⟨i,hi,⟨j,hj,he⟩|⟨e,he,hp',_⟩⟩ := h.attach U hu hne (by simpa)
    · exact ⟨i,hi,j,mem_sdiff.mpr ⟨(internal hn B he).2,hj⟩,he⟩
    · have := hp e (he.symm ▸ hu hi)
      simp [this] at hp'
  by_cases hr : r ∈ T
  · obtain ⟨j,hj⟩ := exists_of_ssubset hs
    obtain ⟨i,hi,k,hk,he⟩ := step (S \ T) sdiff_subset
      ⟨j,mem_sdiff.mpr hj⟩ (by simp [hr])
    have hkt : k ∈ T := by
      obtain ⟨hks,hko⟩ := mem_sdiff.mp hk
      exact by_contra fun ht => hko (mem_sdiff.mpr ⟨hks,ht⟩)
    exact ⟨k,hkt,i,hi,by rw [h.symm]; exact he⟩
  exact step T hs.1 ht hr

/-- The allowance of a nonexceptional member covers all designated
sources and the root credit. Protected charges appear exactly once. -/
theorem member_credit (C : Cover G) {r k : C.Piece} (hk : ¬ C.Exceptional k)
    (A : Schedule G a b P (fiber k) R H)
    (hc : H.card ≤ (C.designatedCorners k).card)
    (hr : k = r → R.Nonempty)
    (p : I → ℝ) (B : I → E → Bool) (hs : ∑ i, p i = 1)
    (hm : ∀ e, (∑ i, if B i e then p i else 0) = 2/3) :
    (∑ i, p i * (3 * (length (A.matrix (B i)) + A.proxy (B i)))) ≤ C.credit r 4 k := by
  apply (A.expected p B hs hm).trans
  have hle : (H.card : ℝ) ≤ C.allowance k :=
    by exact_mod_cast hc.trans (C.designated_allowance hk)
  rw [Cover.credit]
  split
  · rename_i he
    have hn : (1 : ℝ) ≤ R.card := by exact_mod_cast card_pos.mpr (hr he)
    linarith
  · linarith [Nat.cast_nonneg (α := ℝ) R.card]

end
end Gap.Missing
