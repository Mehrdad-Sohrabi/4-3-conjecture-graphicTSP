import Gap.AdaptiveSeparators

/-! # Every vertex outside a maximal connected shore touches it -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP
open scoped Classical
variable {J : MGraph} {a b : J.Edge} {D U : Finset ℕ} {x y w : ℕ}

lemma Touch.vert (h : J.WF) (ht : Touch J D x) : x ∈ J.verts := by
  obtain ⟨_,_,_,_,he⟩ := ht
  exact (Obstruction.vertices h he).1

lemma touches (h : J.WF) (hc : ThreeConnected J) (hd : D.Nonempty)
    (hd' : D ⊆ J.verts.toFinset) (ha : Joins a x y) (hx : Touch J D x)
    (hr : Route a D x y) (hm : ∀ v, Touch J D v → ¬ Route a (insert v D) x y)
    (hw : w ∈ J.verts) (hw' : w ∉ D) : Touch J D w := by
  by_contra hn
  let B := J.verts.toFinset.filter (Touch J D)
  let E := D ∪ B
  have he (v) (hv : Touch J D v) : v ∈ E :=
    mem_union_right _ (mem_filter.mpr ⟨List.mem_toFinset.mpr (hv.vert h),hv⟩)
  have hwE : w ∉ E := by simp [E,B,hw',hn]
  let U := J.verts.toFinset.filter fun v => Route a E w v
  have wu : w ∈ U :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr hw,hwE,hwE,MGraph.Linked.refl _ _⟩
  have no (v) (hv : v ∈ U) : v ∉ E := (mem_filter.mp hv).2.2.1
  have noD (v) (hv : v ∈ U) : v ∉ D := fun hh => no _ hv (mem_union_left _ hh)
  have out (i) (hi : Touch J U i) : i ∉ D := by
    obtain ⟨_,v,hv,f,hf⟩ := hi
    intro hi
    exact no _ hv (he v ⟨noD _ hv,i,hi,f,Or.symm hf⟩)
  have meet (i) (hi : Touch J U i) : Touch J D i := by
    have hiD := out i hi
    have hiv := hi.vert h
    obtain ⟨hno,v,hv,f,hf⟩ := hi
    by_cases hfa : f = a
    · subst f
      have hxi : i = x ∨ v = x := by unfold Joins at hf ha; grind
      exact (hxi.resolve_right (fun heq => no _ hv (heq.symm ▸ he _ hx))).symm ▸ hx
    by_contra hn'
    have hiE : i ∉ E := by simp [E,B,hiD,hn']
    exact hno (mem_filter.mpr ⟨List.mem_toFinset.mpr hiv,
      (mem_filter.mp hv).2.step hfa (Or.symm hf) hiE⟩)
  have many : ∃ i j k, Touch J U i ∧ Touch J U j ∧ Touch J U k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain ⟨c,hc'⟩ := hd
    exact hc U (filter_subset _ _) ⟨w,wu⟩
      ⟨c,List.mem_toFinset.mp (hd' hc'),fun hu => noD _ hu hc',fun hu => out _ hu hc'⟩
  have byway (v) (hv : v ∈ U) (i) (hi : Touch J U i) : Route a (insert i D) v w :=
    (mem_filter.mp hv).2.flip.shrink (insert_subset (he _ (meet _ hi)) subset_union_left)
  refine no_three (w := w) hr U ?_ many
  intro i hi
  refine ⟨hm _ (meet _ hi),?_⟩
  have hiD := out _ hi
  obtain ⟨_,v,hv,f,hf⟩ := hi
  by_cases hfa : f = a
  · subst f
    have hvx : v ≠ x := fun heq => no _ hv (heq.symm ▸ he _ hx)
    have hxy : i = x ∧ v = y := by unfold Joins at hf ha; grind
    exact Or.inr ⟨hxy.1,byway y (hxy.2 ▸ hv)⟩
  left
  intro j hj hne
  exact ((byway v hv j hj).flip.step hfa (Or.symm hf) (by simp [hne,hiD])).flip

def Together (J : MGraph) (D : Finset ℕ) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, J.Linked (· ∈ internalLabels J D) u v

lemma mono_internal (J : MGraph) (hd : D ⊆ U) : internalLabels J D ⊆ internalLabels J U :=
  fun _ hf => mem_filter.mpr ⟨mem_univ _,hd (mem_filter.mp hf).2.1,hd (mem_filter.mp hf).2.2⟩

lemma Together.add (ht : Together J D) (hx : Touch J D x) : Together J (insert x D) := by
  obtain ⟨_,w,hw,f,hf⟩ := hx
  have hf' : f ∈ internalLabels J (insert x D) := by
    have h₁ : x ∈ insert x D := mem_insert_self _ _
    have h₂ : w ∈ insert x D := mem_insert_of_mem hw
    rcases hf with h|h <;> simp [internalLabels,h,hw]
  have hlink : J.Linked (· ∈ internalLabels J (insert x D)) x w := by
    have hh := MGraph.linked_ends (S := (· ∈ internalLabels J (insert x D))) hf'
    rcases hf with h|h <;> rw [h] at hh
    · exact hh
    · exact hh.symm
  have link (u) (hu : u ∈ insert x D) : J.Linked (· ∈ internalLabels J (insert x D)) u w := by
    rcases mem_insert.mp hu with rfl|hu
    · exact hlink
    exact MGraph.Linked.mono (fun _ h => mono_internal J (subset_insert _ _) h) (ht _ hu _ hw)
  exact fun u hu v hv => (link u hu).trans (link v hv).symm

end Gap.Adaptive.Peripheral
