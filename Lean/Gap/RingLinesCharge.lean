import Gap.RingLines

/-!
# Charging a cover after the odd-ring matching

The exceptional four-vertex components also obey the same accounting.
Their three leaves mark their center and exactly two marks are returned.
Thus one unit of the defect pays for the remaining vacant slot.
-/
noncomputable section
namespace Gap.RingLines
open Finset Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {C : Cover G} {i v : V}

private theorem leaf_marks (h : Exception C.U C.F v) (hi : i ∈ neigh C.U v) :
    capacity C.F i = 1 ∧ v ∈ C.m i := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((neigh C.U v).erase i).card by
    rw [card_erase_of_mem hi,h.1]; decide)
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  have he := h.2 i hi b hb hne.symm
  have hn : (neigh C.F i).Nonempty := ⟨b,mem_neigh.mpr he⟩
  have hc : capacity C.F i = 1 := by simp [capacity,hn]
  have hm : C.m i = neigh C.U i := by
    apply eq_of_subset_of_card_le (C.full.subset i)
    rw [C.full.card,hc,min_eq_right (C.corner i b he)]
  exact ⟨hc,by rw [hm]; exact mem_neigh.mpr (mem_neigh.mp hi).symm⟩

private theorem center (h : Exception C.U C.F v) :
    vacancy C v = 0 ∧ (neigh C.U v \ C.m v).card = 1 := by
  have hn : ¬ (neigh C.F v).Nonempty := by
    rintro ⟨j,hj⟩
    have ht := C.corner v j (mem_neigh.mp hj)
    rw [h.1] at ht
    omega
  have he : kept C.m v = C.m v := by
    ext i
    exact mem_kept.trans ⟨And.left,fun hi =>
      ⟨hi,(leaf_marks (C:=C) h (C.full.subset _ hi)).2⟩⟩
  rw [vacancy,he,card_sdiff_of_subset (C.full.subset _),C.full.card,h.1,capacity,ite_eq_right hn]
  decide

theorem removed_vacancy (C : Cover G) :
    ∑ i ∈ removed C.U C.F, vacancy C i ≤ (centers C.U C.F).card := by
  let f (i v : V) : ℕ := if i ∈ neigh C.U v \ C.m v then 1 else 0
  have hv (v : V) (h : v ∈ centers C.U C.F) : ∑ i, f i v = 1 := by
    have ht := (center (C:=C) (mem_filter.mp h).2).2
    simp only [f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one,ht]
  calc
    _ ≤ ∑ i ∈ removed C.U C.F, ∑ v ∈ centers C.U C.F, f i v := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨v,h,he⟩ := (mem_filter.mp hi).2
      rcases he with rfl|hi
      · rw [(center (C:=C) h).1]; exact Nat.zero_le _
      have hv' : v ∈ centers C.U C.F := mem_filter.mpr ⟨mem_univ _,h⟩
      apply le_trans _ (single_le_sum (f:=f i) (fun _ _ => Nat.zero_le _) hv')
      have hai := mem_neigh.mpr hi
      obtain ⟨hc,hm⟩ := leaf_marks (C:=C) h hai
      rw [vacancy,hc]
      by_cases ht : i ∈ C.m v
      · have hk := card_pos.mpr (show (kept C.m i).Nonempty from
          ⟨v,mem_kept.mpr ⟨hm,ht⟩⟩)
        omega
      · rw [show f i v = 1 from ite_eq_left (mem_sdiff.mpr ⟨hai,ht⟩)]
        omega
    _ ≤ ∑ i, ∑ v ∈ centers C.U C.F, f i v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [sum_comm,sum_congr rfl hv]; simp

theorem vacancy_bound (C : Cover G) : C.P.card + ∑ i, vacancy C i ≤ C.defect := by
  rw [← sum_add_sum_compl (removed C.U C.F),Cover.defect]
  exact Nat.add_le_add_left (Nat.add_le_add_right (removed_vacancy C) _) _

theorem Completion.bound (h : Completion C F) :
    ∑ i, weight F C.P i ≤ C.defect + (cycles C.F ∅).card + (cycles F C.P).card := by
  rw [h.cost]
  have := vacancy_bound C
  omega

/-- Convert any cover, including those with exceptional components,
to a charged graph of maximum degree two. -/
theorem reduce (C : Cover G) :
    ∃ (F : SimpleGraph V) (w : V → ℕ), F ≤ G ∧ DegreeTwo F ∧ Lines.Charge F w ∧
      ∑ i, w i ≤ C.defect + (cycles C.F ∅).card + (cycles F C.P).card := by
  obtain ⟨F,h⟩ := complete C
  exact ⟨F,weight F C.P,h.host,h.degree,charge F C.P,h.bound⟩

theorem reduce_hits (C : Cover G) :
    ∃ (F : SimpleGraph V) (w : V → ℕ), F ≤ G ∧ DegreeTwo F ∧ Lines.Charge F w ∧
      ∀ R B : Finset V, Hits C.F ∅ R → Hits F C.P B →
        ∑ i, w i ≤ C.defect + R.card + B.card := by
  obtain ⟨F,w,hf,hd,hc,hb⟩ := reduce C
  exact ⟨F,w,hf,hd,hc,fun _ _ hr hs => hb.trans
    (Nat.add_le_add (Nat.add_le_add_left (cycles_le hr) _) (cycles_le hs))⟩

end Gap.RingLines
