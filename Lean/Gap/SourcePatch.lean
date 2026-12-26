import Gap.SourceSecond

/-! At an inactive shore the two boundary labels agree. Only pairs
outside that shore need to be split. An initial shore leaves the
ordinary exit paired. A noninitial shore pays for leaving it unpaired. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

structure Patch (G : SimpleGraph V) (L : Exterior X V D) (p a c : V) (d : D)
    (Z : Finset V) (A B : E → V) (f : V → ℕ) : Prop extends Plan G c p A B f where
  outside : p ∉ Z
  other : a ∉ Z
  ne : a ≠ p
  exit : Exit L a d
  active : c ∉ Z → L.Effective c
  thin : c ∈ Z → (inc A B a).card ≤ 2

namespace Patch
def targets (A : E → V) (Z : Finset V) (c a : V) : Finset (X ⊕ V) :=
  if c ∈ Z then (twoPairs A a).erase (inr c) else pairs A

def mark (A : E → V) (Z : Finset V) (c a : V) (d : D) : X ⊕ V → D ⊕ E → Bool :=
  if c ∈ Z then extra A a d else marked A

variable (h : Patch G L p a c d Z A B f)
include h

omit [Fintype X] [Fintype V] in
theorem second (hc : c ∈ Z) : Second L A B p c a d :=
  ⟨h.exit,h.ne,(ne_of_mem_of_not_mem hc h.other).symm,.inl (h.thin hc)⟩

omit [Fintype X] in
theorem count : ∀ i ∈ targets (X:=X) A Z c a,
    ((inc (L.tail A) (L.head B) i).filter fun e => mark A Z c a d i e).card = 2 := by
  intro x hx
  by_cases hc : c ∈ Z
  · simp only [targets,mark,ite_eq_left hc,mem_erase] at hx ⊢
    exact (h.second hc).count h.toPlan _ hx.2
  simp only [targets,mark,ite_eq_right hc] at hx ⊢
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [marked_set,card_image_of_injective _ Sum.inr_injective]
  exact (mem_filter.mp hi).2

theorem safe_pairs : ∀ i ∈ targets (X:=X) A Z c a,
    Safe (L.tail A) (L.head B) i (mark A Z c a d i) := by
  intro x hx
  by_cases hc : c ∈ Z
  · simp only [targets,mark,ite_eq_left hc,mem_erase] at hx ⊢
    have hm : ∃ i, x = inr i := by
      rcases mem_insert.mp hx.2 with h'|h'
      · exact ⟨_,h'⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp h'
      exact ⟨_,hi.symm⟩
    obtain ⟨i,rfl⟩ := hm
    have hip : i ≠ p := by
      rintro rfl
      have hi : inr i ∈ pairs (X:=X) A :=
        (mem_insert.mp hx.2).resolve_left (fun he => h.ne (inr.inj he.symm))
      obtain ⟨j,hj,he⟩ := mem_image.mp hi
      have h₂ := (mem_filter.mp hj).2
      rw [inr.inj he,h.sink,card_empty] at h₂
      contradiction
    obtain ⟨e,he⟩ := h.down i hip
    obtain ⟨j,hj⟩ := h.up i (fun he => hx.1 (congrArg inr he)) hip
    have ht : A j ≠ i := fun h' => h.loopless _ (h'.trans hj.symm)
    exact ⟨inr e,inr j,inr (B e),inr (A j),by simp [extra,marked,he],
      by simp [extra,marked,ht],Or.inl ⟨congrArg inr he,rfl⟩,Or.inr ⟨congrArg inr hj,rfl⟩,
      h.inside L i _ _ (fun h' => h.loopless _ (he.trans h'.symm)) ht⟩
  simp only [targets,mark,ite_eq_right hc] at hx ⊢
  exact h.split_safe (h.active hc) _ hx

def reserve (A : E → V) (Z : Finset V) (c a : V) (j : E) (e : E) : Bool :=
  if A e ∈ Z then decide (e = j) else
    decide ((exits A (A e)).card = 1 ∧ ¬ (c ∈ Z ∧ A e = a))

omit [Fintype X] in
theorem used (C : D ⊕ E → Bool) (j : E)
    (hg : Good (L.tail A) (L.head B) (targets A Z c a) (mark A Z c a d) C)
    (i : V) (hi : i ≠ p) (ho : i ∉ Z) (ht : i = a → C (inl d) = false) :
    ∃ e, A e = i ∧ 0 < copies (reserve A Z c a j) (C ∘ inr) e := by
  by_cases hm : inr i ∈ targets (X:=X) A Z c a
  · obtain ⟨j,_,hx,hy⟩ := (hg _).2.2 hm
    cases j with
    | inl j =>
      unfold mark at hx
      split at hx <;> simp [extra,marked] at hx
      grind
    | inr j =>
      have ha : A j = i := by unfold mark at hx;split at hx <;> simpa [extra,marked] using hx
      exact ⟨j,ha,by simp [copies,hy]⟩
  obtain ⟨e,he⟩ := h.down i hi
  have hc : ¬ (c ∈ Z ∧ i = a) := by
    rintro ⟨hc,rfl⟩
    exact hm (by simp [targets,hc,twoPairs,(ne_of_mem_of_not_mem hc ho).symm])
  have h₂ : (exits A i).card ≠ 2 := by
    intro hh
    have hp : inr i ∈ pairs (X:=X) A := mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
    apply hm
    by_cases h' : c ∈ Z
    · simpa [targets,h',twoPairs,(ne_of_mem_of_not_mem h' ho).symm] using
        (show inr i ∈ twoPairs (X:=X) A a from mem_insert_of_mem hp)
    simpa [targets,h']
  have := h.at_most_two _ hi
  have := card_pos.mpr (show (exits A i).Nonempty from ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have h₁ : (exits A i).card = 1 := by omega
  exact ⟨e,he,by cases he' : C (inr e) <;> simp [copies,reserve,he,ho,h₁,hc,he']⟩

end Patch
end Gap.Source
