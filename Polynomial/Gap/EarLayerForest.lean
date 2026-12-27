import Gap.EarLayerBase

/-! # Keeping a forest at the two copies of the block root -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E} {F : SimpleGraph V}
   {K D : Finset V} {f : V → V} {r : V}

abbrev Pt (D : Finset V) := Option (Option ↥D)
abbrev node (i : ↥D) : Pt D := some (some i)
abbrev leftRoot (D : Finset V) : Pt D := some none
abbrev rightRoot (D : Finset V) : Pt D := none

def fold (r : V) (w : Pt D) : V := ((w.getD none).map Subtype.val).getD r

omit [Fintype V] [DecidableEq V] in
lemma eq_node (hr : r ∉ D) {i : ↥D} {w : Pt D} (h : fold r w = i.val) : w = node i := by
  rcases w with (_|_|j)
  · exact (hr ((show r = i.val from h).symm ▸ i.property)).elim
  · exact (hr ((show r = i.val from h).symm ▸ i.property)).elim
  exact congrArg some (congrArg some (Subtype.ext h))

omit [Fintype V] [DecidableEq V] in
lemma fold_ne_root (hr : r ∉ D) {x y : Pt D} (h : fold r x = fold r y)
    (hn : fold r x ≠ r) : x = y := by
  rcases x with (_|_|i)
  · exact (hn rfl).elim
  · exact (hn rfl).elim
  exact (eq_node hr (i:=i) h.symm).symm

omit [Fintype V] [DecidableEq V] in
lemma fold_root (hr : r ∉ D) {x : Pt D} (h : fold r x = r) :
    x = leftRoot D ∨ x = rightRoot D := by
  rcases x with (_|_|i)
  · exact .inr rfl
  · exact .inl rfl
  exact (hr ((show i.val = r from h) ▸ i.property)).elim

def rods (F : SimpleGraph V) (r : V) (J : SimpleGraph (Pt D)) (pick : Pt D → Pt D) :
    SimpleGraph (Pt D) where
  Adj x y := J.Adj x y ∧ (fold r x = fold r y ∨ F.Adj (fold r x) (fold r y) ∧
    (fold r x = r → x = pick y) ∧ (fold r y = r → y = pick x))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp Eq.symm (fun h' => ⟨h'.1.symm,h'.2.2,h'.2.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma acyclic (ha : Forest.Acyclic F) (hr : r ∉ D)
    (J : SimpleGraph (Pt D)) (pick : Pt D → Pt D) : Forest.Acyclic (rods F r J pick) := by
  intro A hA
  obtain ⟨x,hx,hl⟩ := ha _ (hA.image (fold r))
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  let adj (y z : Pt D) := (rods F r J pick).Adj y z
  have unique (v w : Pt D) (hv : v ∈ A) (hw : w ∈ A)
      (hf : F.Adj (fold r u) (fold r v)) (hg : F.Adj (fold r u) (fold r w)) :
      fold r v = fold r w :=
    card_le_one.mp hl _ (mem_inter.mpr ⟨mem_neigh.mpr hf,mem_image_of_mem _ hv⟩)
      _ (mem_inter.mpr ⟨mem_neigh.mpr hg,mem_image_of_mem _ hw⟩)
  by_cases hn : fold r u = r
  · have slim (z : Pt D) (_hz : z ∈ A) (he : fold r z = r)
        (he' : ∀ v ∈ A, adj z v → fold r v = r) :
        ((neigh (rods F r J pick) z) ∩ A).card ≤ 1 := by
      apply card_le_one.mpr
      intro v hv w hw
      have h₁ := mem_neigh.mp (mem_inter.mp hv).1
      have h₂ := mem_neigh.mp (mem_inter.mp hw).1
      have hv' := fold_root hr (he' v (mem_inter.mp hv).2 h₁)
      have hw' := fold_root hr (he' w (mem_inter.mp hw).2 h₂)
      have hz' := fold_root hr he
      have := h₁.ne
      have := h₂.ne
      grind
    by_cases h : ∀ v ∈ A, adj u v → fold r v = r
    · exact ⟨u,hu,slim u hu hn h⟩
    push Not at h
    obtain ⟨v,hv,ha,hne⟩ := h
    have hf := ha.2.resolve_left (fun e => hne (e.symm.trans hn))
    by_cases hz : ∃ z ∈ A, fold r z = r ∧ z ≠ u
    · obtain ⟨z,hz,he,hne'⟩ := hz
      refine ⟨z,hz,slim z hz he ?_⟩
      intro w hw hadj
      by_contra hh
      have hg := hadj.2.resolve_left (fun e => hh (e.symm.trans he))
      have hwe := unique v w hv hw hf.1 (by rw [hn.trans he.symm];exact hg.1)
      have hvw := fold_ne_root hr hwe hne
      exact hne' ((hg.2.1 he).trans ((congrArg pick hvw.symm).trans (hf.2.1 hn).symm))
    refine ⟨u,hu,card_le_one.mpr ?_⟩
    have eq (w : Pt D) (hw : w ∈ A) (ha : adj u w) : w = v := by
      have hn' : fold r w ≠ r := fun hh => hz ⟨w,hw,hh,ha.ne.symm⟩
      have hg := ha.2.resolve_left (fun e => hn' (e.symm.trans hn))
      exact (fold_ne_root hr (unique v w hv hw hf.1 hg.1) hne).symm
    intro a ha b hb
    exact (eq _ (mem_inter.mp ha).2 (mem_neigh.mp (mem_inter.mp ha).1)).trans
      (eq _ (mem_inter.mp hb).2 (mem_neigh.mp (mem_inter.mp hb).1)).symm
  refine ⟨u,hu,card_le_one.mpr ?_⟩
  intro v hv w hw
  have h₁ := mem_neigh.mp (mem_inter.mp hv).1
  have h₂ := mem_neigh.mp (mem_inter.mp hw).1
  have hv' := h₁.2.resolve_left (fun e => h₁.ne (fold_ne_root hr e hn))
  have hw' := h₂.2.resolve_left (fun e => h₂.ne (fold_ne_root hr e hn))
  have h := unique _ _ (mem_inter.mp hv).2 (mem_inter.mp hw).2 hv'.1 hw'.1
  by_cases hm : fold r v = r
  · exact (hv'.2.2 hm).trans (hw'.2.2 (h.symm.trans hm)).symm
  exact fold_ne_root hr h hm

end Gap.Ear.Layer
