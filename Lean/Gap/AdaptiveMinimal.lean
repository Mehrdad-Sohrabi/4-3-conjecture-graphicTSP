import Gap.AdaptiveContract

/-! # Choosing a primitive three-edge shore away from the distinguished vertex -/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {a : ℕ}

structure Minimal (J : MGraph) (U : Finset ℕ) : Prop where
  shore : ThreeShore J U
  minimal : ∀ W, ThreeShore J W → W ⊆ U → W = U

lemma reverse (h : J.WF) (H : ThreeShore J U) : ThreeShore J (J.verts.toFinset \ U) := by
  refine ⟨sdiff_subset,H.2.2.1,?_,?_⟩
  · have hs : U ⊆ J.verts.toFinset \ (J.verts.toFinset \ U) := by
      intro i hi
      exact mem_sdiff.mpr ⟨H.1 hi,fun hh => (mem_sdiff.mp hh).2 hi⟩
    exact H.2.1.trans (card_le_card hs)
  rw [boundary_complement h]
  exact H.2.2.2

theorem select (h : J.WF) (a : ℕ) (hn : ∃ U, ThreeShore J U) :
    ∃ U, Minimal J U ∧ a ∉ U := by
  let F := J.verts.toFinset.powerset.filter (fun U => ThreeShore J U ∧ a ∉ U)
  have ne : F.Nonempty := by
    obtain ⟨U,hu⟩ := hn
    by_cases ha : a ∈ U
    · exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,reverse h hu,
        fun hh => (mem_sdiff.mp hh).2 ha⟩⟩
    exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hu.1,hu,ha⟩⟩
  obtain ⟨U,hu,hm⟩ := exists_min_image F card ne
  obtain ⟨hs,ha⟩ := (mem_filter.mp hu).2
  exact ⟨U,⟨hs,fun W hw sub => eq_of_subset_of_card_le sub
    (hm _ (mem_filter.mpr ⟨mem_powerset.mpr hw.1,hw,fun hh => ha (sub hh)⟩))⟩,ha⟩

lemma lift_side (_ha : a ∉ U) (W : Finset ℕ) (hw : W ⊆ (graph J U a).verts.toFinset)
    (hn : a ∉ W) : W ⊆ U := by
  intro i hi
  exact ((mem_graph _).mp (List.mem_toFinset.mp (hw hi))).resolve_left (fun he => hn (he ▸ hi))

lemma contract (h : Cubic3 J) (H : ThreeShore J U) (ha : a ∉ U) :
    Cubic3 (graph J U a) := by
  have wf' := wf h.wf ha
  have lower (W) (hw : W ⊆ (graph J U a).verts.toFinset) (hn : W.Nonempty) (hx : a ∉ W) :
      3 ≤ (boundary (graph J U a) W).card := by
    have sub := lift_side ha W hw hx
    rw [lift J ha sub]
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (J.verts.toFinset \ U).card from
      lt_of_lt_of_le (by decide : 0 < 2) H.2.2.1)
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    exact h.cut W (sub.trans H.1) hn ⟨v,List.mem_toFinset.mp hv,fun hh => hv' (sub hh)⟩
  refine ⟨wf',?_,?_⟩
  · intro v hv
    rcases (mem_graph _).mp hv with rfl|hv
    · rw [hub_degree J ha];exact H.2.2.2
    rw [local_degree J ha hv]; exact h.cubic _ (List.mem_toFinset.mp (H.1 hv))
  · rintro W hw hn ⟨v,hv,hv'⟩
    by_cases hx : a ∈ W
    · rw [← boundary_complement wf']
      exact lower _ sdiff_subset ⟨v,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv,hv'⟩⟩
        (fun h' => (mem_sdiff.mp h').2 hx)
    exact lower _ hw hn hx

lemma size (H : ThreeShore J U) (ha : a ∉ U) :
    3 ≤ (graph J U a).verts.toFinset.card := by
  simp only [graph,toList_toFinset,card_insert_of_notMem ha]
  have := H.2.1
  omega

lemma primitive (h : Cubic3 J) (m : Minimal J U) (ha : a ∉ U) : Primitive (graph J U a) := by
  have hh := contract h m.shore ha
  have no (W) (hw : ThreeShore (graph J U a) W) (hn : a ∉ W) : False := by
    have sub := lift_side ha W hw.1 hn
    have hs : ThreeShore J W := ⟨sub.trans m.shore.1,hw.2.1,
      m.shore.2.2.1.trans (card_le_card (sdiff_subset_sdiff_right _ sub)),
      (lift J ha sub).symm.trans hw.2.2.2⟩
    obtain rfl := m.minimal W hs sub
    have := hw.2.2.1
    simp only [graph,toList_toFinset] at this
    have he : insert a W \ W ⊆ ({a} : Finset ℕ) := by
      intro i hi; simp at hi ⊢;tauto
    have := card_le_card he
    simp only [card_singleton] at this
    omega
  apply hh.primitive
  intro W hw
  by_cases hn : a ∈ W
  · exact no _ (reverse hh.wf hw) (fun h' => (mem_sdiff.mp h').2 hn)
  exact no W hw hn

end Gap.Adaptive.Cut
