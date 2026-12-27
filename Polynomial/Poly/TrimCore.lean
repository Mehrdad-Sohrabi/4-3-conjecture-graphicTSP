import Poly.Trim

namespace Poly.Trim
open Gap Gap.Slots Finset

variable {n : ℕ} {A : Rows} {s : List ℕ} {m : Fin n → Finset (Fin n)}
    {U : SimpleGraph (Fin n)} {cap : Fin n → ℕ}

def Bound (m : Fin n → Finset (Fin n)) := ∀ v, (m v).card ≤ 2

theorem peel_iff (ha : A.length = n) (hb : Bound (marks n A)) (i : Fin n) (k : ℕ) :
    i.val ∈ peel A s k ↔ i.val ∈ s ∧ (kept (marks n A) i).card = 2 ∧
      kept (marks n A) i ⊆ elems n s := by
  simp only [peel,List.mem_filter,ha,Bool.and_eq_true,beq_iff_eq,neighbors_card,
    List.all_eq_true,List.contains_iff_mem]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hc,h⟩
    have hh (j : Fin n) (hj : j ∈ marks n A i) : i ∈ marks n A j ∧ j ∈ elems n s := by
      simpa using h _ (mem_elems.mp ((neighbors_eq A i).symm ▸ hj : j ∈ elems n
        (neighbors (List.range n) A i.val)))
    have he : kept (marks n A) i = marks n A i := by
      ext j
      rw [mem_kept]
      exact ⟨And.left,fun hj => ⟨hj,(hh j hj).1⟩⟩
    rw [he]
    exact ⟨hc,fun j hj => (hh j hj).2⟩
  rintro ⟨hc,hs⟩
  have he : kept (marks n A) i = marks n A i :=
    eq_of_subset_of_card_le (filter_subset _ _) (hc.symm ▸ hb i)
  refine ⟨he ▸ hc,?_⟩
  intro j hj
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  let v : Fin n := ⟨j,hj'⟩
  have hv : v ∈ kept (marks n A) i := by
    rw [he,← neighbors_eq]
    exact mem_elems.mpr hj
  exact ⟨mem_marks.mp (mem_kept.mp hv).2,mem_elems.mp (hs hv)⟩

theorem core_spec (ha : A.length = n) (hb : Bound (marks n A)) (i : Fin n) :
    i.val ∈ core A ↔ ∃ T, Closed (marks n A) T ∧ i ∈ T := by
  let M := marks n A
  have preserve (T : Finset (Fin n)) (h : Closed M T) (ks : List ℕ)
      (s : List ℕ) (hs : T ⊆ elems n s) :
      T ⊆ elems n (ks.foldl (peel A) s) := by
    induction ks generalizing s with
    | nil => exact hs
    | cons k ks ih =>
      apply ih
      intros j hj
      exact mem_elems.mpr ((peel_iff ha hb j k).mpr
        ⟨mem_elems.mp (hs hj),(h j hj).1,((h j hj).2).trans hs⟩)
  have stop (ks : List ℕ) (s : List ℕ) (hs : (elems n s).card ≤ ks.length) :
      Closed M (elems n (ks.foldl (peel A) s)) := by
    induction ks generalizing s with
    | nil =>
      have hz : elems n s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
      intro j hj
      exact (notMem_empty j (hz ▸ hj)).elim
    | cons k ks ih =>
      have sub : elems n (peel A s k) ⊆ elems n s :=
        fun j hj => mem_elems.mpr ((peel_iff ha hb j k).mp (mem_elems.mp hj)).1
      by_cases h : elems n s ⊆ elems n (peel A s k)
      · have hc : Closed M (elems n s) :=
          fun j hj => ((peel_iff ha hb j k).mp (mem_elems.mp (h hj))).2
        have hsup := preserve _ hc ks _ h
        have filter (l t : List ℕ) : (l.foldl (peel A) t).Sublist t := by
          induction l generalizing t with
          | nil => exact List.Sublist.refl _
          | cons _ _ ih' => exact (ih' _).trans List.filter_sublist
        have hs' : elems n (ks.foldl (peel A) (peel A s k)) ⊆ elems n s :=
          fun _ hj => sub (mem_elems.mpr ((filter ks _).subset (mem_elems.mp hj)))
        rw [List.foldl_cons,Subset.antisymm hs' hsup]
        exact hc
      have := card_lt_card (show elems n (peel A s k) ⊂ elems n s from ⟨sub,h⟩)
      rw [List.length_cons] at hs
      exact ih _ (by omega)
  rw [core,ha]
  constructor
  · intro hi
    exact ⟨_,stop (List.range n) (List.range n) ((valid_range n).card.le),mem_elems.mpr hi⟩
  rintro ⟨T,hT,hi⟩
  exact mem_elems.mp (preserve T hT _ _ (fun j _ =>
    mem_elems.mpr (List.mem_range.mpr j.isLt)) hi)

end Poly.Trim
