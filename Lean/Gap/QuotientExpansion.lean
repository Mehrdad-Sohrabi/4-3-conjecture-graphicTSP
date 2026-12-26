import Gap.QuotientAux

/-!
# Restoring the internal edges

A labelled bridgeless augmentation of the contraction gives a labelled
bridgeless graph on the original vertex set. A cut not separating any
internal edge is a union of whole fibers. Every other cut already has
an internal crossing. The construction exposes the physical endpoints
needed by the parity distribution.
-/
noncomputable section
namespace Gap.Contraction.Plan
open Finset Labelled
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
    {P : Plan M G} (C : P.Selection)

abbrev Interior (M : SimpleGraph V) := {p : V × V //
  (core M).Adj p.1 p.2 ∧ Fintype.equivFin V p.1 < Fintype.equivFin V p.2}

abbrev Label := Interior M ⊕ Arc C

def a : Label C → V := Sum.elim (fun e => e.val.1) (start C)
def b : Label C → V := Sum.elim (fun e => e.val.2) (finish C)

omit [DecidableEq V] in
lemma host (hm : M ≤ G) (e) : G.Adj (a C e) (b C e) := by
  cases e with
  | inl x => exact hm x.property.1.1
  | inr x => exact (physical_arc C x).1

omit [DecidableEq V] in
lemma inner_edge {i j} (h : (core M).Adj i j) :
    ∃ e : Interior M, e.val = (i,j) ∨ e.val = (j,i) := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne h.ne) with hlt|hlt
  · exact ⟨⟨(i,j),h,hlt⟩,.inl rfl⟩
  · exact ⟨⟨(j,i),h.symm,hlt⟩,.inr rfl⟩

omit [DecidableEq V] in
lemma kept {i j} (h : M.Adj i j) :
    ∃ e, (a C e = i ∧ b C e = j) ∨ (a C e = j ∧ b C e = i) := by
  by_cases hn : part M i = part M j
  · obtain ⟨e,he|he⟩ := inner_edge (internal.mpr ⟨h,hn⟩)
    · exact ⟨.inl e,.inl ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩
    · exact ⟨.inl e,.inr ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩
  obtain ⟨e,he⟩ := preset C h hn
  exact ⟨.inr (.inl e),he⟩

lemma expanded : noBridge (a C) (b C) := by
  intro S e hi hj
  cases e with
  | inl e =>
    change e.val.1 ∈ S at hi
    change e.val.2 ∉ S at hj
    obtain ⟨i,hi',j,hj',he,hne⟩ := core_bridgeless M S _ _ hi hj e.property.1
    obtain ⟨d,hd|hd⟩ := inner_edge he
    · refine ⟨.inl d,?_,?_⟩
      · intro h
        obtain rfl := Sum.inl.inj h
        exact hne.elim (fun h => h (congrArg Prod.fst hd.symm))
          (fun h => h (congrArg Prod.snd hd.symm))
      · simp [a,b,hd,hi',hj']
    · refine ⟨.inl d,?_,?_⟩
      · intro h
        obtain rfl := Sum.inl.inj h
        simp [hd,hj'] at hi
      · simp [a,b,hd,hi',hj']
  | inr e =>
    by_cases hc : ∃ i ∈ S, ∃ j ∉ S, (core M).Adj i j
    · obtain ⟨i,hi',j,hj',he⟩ := hc
      obtain ⟨d,hd|hd⟩ := inner_edge he
      · exact ⟨.inl d,by simp,by simp [a,b,hd,hi',hj']⟩
      · exact ⟨.inl d,by simp,by simp [a,b,hd,hi',hj']⟩
    have closed {x y} (h : (core M).Reachable x y) (hx : x ∈ S) : y ∈ S := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact hx
      | tail _ he ih => exact by_contra fun hn => hc ⟨_,ih,_,hn,he⟩
    let T := S.image (part M)
    have mem (x) : part M x ∈ T ↔ x ∈ S := by
      constructor
      · intro h
        obtain ⟨y,hy,he⟩ := mem_image.mp h
        exact closed (same.mp he) hy
      exact fun h => mem_image_of_mem _ h
    have low (u) : src C u ∈ T ↔ a C (.inr u) ∈ S := by
      rw [← (physical_arc C u).2.1,mem]; rfl
    have high (u) : dst C u ∈ T ↔ b C (.inr u) ∈ S := by
      rw [← (physical_arc C u).2.2,mem]; rfl
    have nb : noBridge (src C) (dst C) := Links.Tree.covered_noBridge (P.cuts C)
    obtain ⟨d,hne,hcross⟩ := nb T e ((low e).mpr hi) (mt (high e).mp hj)
    rw [low,high] at hcross
    exact ⟨.inr d,fun h => hne (Sum.inr.inj h),hcross⟩

theorem joint (hm : M ≤ G) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → Label C → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i v, Even ((inc (a C) (b C) v).filter fun e => B i e).card ∧
      ((inc (a C) (b C) v).card = 3 → ((inc (a C) (b C) v).filter fun e => B i e).card = 2)) ∧
    ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3 :=
  parity _ _ (fun e => (host C hm e).ne) (expanded C)

end Gap.Contraction.Plan
