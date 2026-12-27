import Gap.SourceCold

/-! # Safety outside a quiet shore with two terminal sinks -/
noncomputable section
namespace Gap.Source.Dual
open Finset Sum Labelled Circle.Stem Slots Terminal Missing Gap.Source.Patch
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G H : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}
    {j k : E} {x y : ↥Z}

def blocked (A : E → V) (Z : Finset V) : Finset (X ⊕ V) :=
  (pairs A).filter fun x => ¬ ∃ i ∈ Z, x = inr i

def feeBit (A : E → V) (Z : Finset V) (j : E) (e : E) : Bool :=
  if A e ∈ Z then decide (e = j) else sole A e

variable (h : Dual H c p a A B f)
include h
omit [Fintype D] in
theorem split_outside (hl : L.Linked p a) (hc : c ∈ Z) :
    ∀ i ∈ blocked (X:=X) A Z, Safe (L.tail A) (L.head B) i (marked A i) := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hd := (mem_filter.mp hi).2
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (exits A i).card by omega)
  have he' := (mem_filter.mp he).2
  have hi' : i ≠ c := by rintro rfl; simp [hc] at hn
  have hip : Inner p a i := he' ▸ h.tails e
  obtain ⟨d,hd'⟩ := h.up i hi' hip
  have ht : A d ≠ i := fun h' => h.loopless _ (h'.trans hd'.symm)
  exact ⟨inr e,inr d,inr (B e),inr (A d),by simp [marked,he'],by simp [marked,ht],
    Or.inl ⟨congrArg inr he',rfl⟩,Or.inr ⟨congrArg inr hd',rfl⟩,
    h.inside hl i hip _ _ (fun h' => h.loopless _ (he'.trans h'.symm)) ht⟩

omit [Fintype X] in
theorem usable_off (j : E) (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (blocked A Z) (marked A) C)
    (i : V) (hi : Inner p a i) (hz : i ∉ Z) :
    ∃ e, A e = i ∧ 0 < copies (feeBit A Z j) (C ∘ inr) e := by
  obtain ⟨e,he⟩ := h.down _ hi
  by_cases hh : (exits A i).card = 1
  · exact ⟨e,he,by cases hj' : C (inr e) <;> simp [copies,feeBit,hz,sole,he,hh,hj']⟩
  have hpos := card_pos.mpr (show (exits A i).Nonempty from
    ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have := h.bound i hi
  have hm : inr i ∈ pairs (X:=X) A :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
  obtain ⟨j,_,hx,hy⟩ := (hg _).2.2 (mem_filter.mpr ⟨hm,by simp [hz]⟩)
  cases j with
  | inl j => simp [marked] at hx
  | inr j => exact ⟨j,by simpa [marked] using hx,by simp [copies,hy]⟩

end Gap.Source.Dual
