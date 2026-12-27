import Gap.AdaptiveThreeTerminal

/-! # From edge connectivity to vertex connectivity in cubic kernels -/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {v w : ℕ} {e f : J.Edge}

/-- Every nonempty proper shore of the kernel has at least three labels. -/
structure Cubic3 (J : MGraph) : Prop where
  wf : J.WF
  cubic : J.IsCubic
  cut : ∀ U ⊆ J.verts.toFinset, U.Nonempty → (∃ i ∈ J.verts, i ∉ U) →
    3 ≤ (boundary J U).card

namespace Cubic3

lemma cross_mem : e ∈ boundary J U ↔ ((J.ends e).1 ∈ U ↔ (J.ends e).2 ∉ U) := by
  simp [boundary,Crosses]

lemma witness {e : J.Edge} (he : e ∈ boundary J U) :
    ∃ u ∈ U, ∃ w, Touch J U w ∧ Joins e w u := by
  have hh := cross_mem.mp he
  by_cases h : (J.ends e).1 ∈ U
  · exact ⟨_,h,_,⟨hh.mp h,_,h,e,Or.inr rfl⟩,Or.inr rfl⟩
  have h' : (J.ends e).2 ∈ U := by tauto
  exact ⟨_,h',_,⟨h,_,h',e,Or.inl rfl⟩,Or.inl rfl⟩

variable (H : Cubic3 J)
include H

lemma move_two (hu : U ⊆ J.verts.toFinset) (hn : U.Nonempty) (hc : (boundary J U).card = 3)
    (hv : v ∈ J.verts) (hv' : v ∉ U) (ho : ∃ i ∈ J.verts, i ∉ insert v U)
    (he : e ∈ boundary J U) (hf : f ∈ boundary J U)
    (he' : J.Incident e v) (hf' : J.Incident f v) : e = f := by
  by_contra hne
  let F : Finset J.Edge := {e,f}
  have sub : F ⊆ boundary J U := by intro i hi; simp only [F,mem_insert,mem_singleton] at hi; grind
  have sub' : F ⊆ Peripheral.star J v := by
    intro i hi
    simp only [F,mem_insert,mem_singleton] at hi
    rw [mem_star]
    grind
  have change (i : J.Edge) : i ∈ boundary J (insert v U) ↔
      (i ∈ boundary J U ↔ i ∉ Peripheral.star J v) := by
    have hloop := H.wf.fst_ne_snd i
    simp only [cross_mem,mem_star,mem_insert,MGraph.Incident]
    grind
  have hh : boundary J (insert v U) ⊆ (boundary J U \ F) ∪ (Peripheral.star J v \ F) := by
    intro i hi
    rw [change] at hi
    have h₁ : i ∈ F → i ∈ boundary J U := fun h => sub h
    have h₂ : i ∈ F → i ∈ Peripheral.star J v := fun h => sub' h
    simp only [mem_union,mem_sdiff]
    tauto
  have le := (card_le_card hh).trans (card_union_le _ _)
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset sub',hc,
    show (Peripheral.star J v).card = 3 from H.cubic v hv,
    show F.card = 2 from card_pair hne] at le
  have := H.cut _ (insert_subset (List.mem_toFinset.mpr hv) hu) (hn.mono (subset_insert _ _)) ho
  omega

lemma simple (hsize : 3 ≤ J.verts.toFinset.card) : SimpleStars J := by
  intro u v huv e f heu hev hfu hfv
  have verts (i) (hi : J.Incident e i) : i ∈ J.verts := by
    rcases hi with rfl|rfl
    · exact H.wf.fst_mem _
    · exact H.wf.snd_mem _
  have hu := verts _ heu
  have hv := verts _ hev
  have eq (i : J.Edge) : i ∈ boundary J {u} ↔ J.Incident i u := by
    have hn := H.wf.fst_ne_snd i
    simp only [cross_mem,mem_singleton,MGraph.Incident]
    grind
  have cut : boundary J {u} = Peripheral.star J u := by ext i;rw [eq,mem_star]
  have ext : ∃ i ∈ J.verts, i ∉ insert v ({u} : Finset ℕ) := by
    by_contra! h
    have hs : J.verts.toFinset ⊆ {v,u} := fun i hi => h i (List.mem_toFinset.mp hi)
    have := (card_le_card hs).trans card_le_two
    omega
  exact H.move_two (singleton_subset_iff.mpr (List.mem_toFinset.mpr hu)) (singleton_nonempty _)
    (by rw [cut];exact H.cubic _ hu) hv (by simp [huv.symm]) ext
    ((eq _).mpr heu) ((eq _).mpr hfu) hev hfv

lemma three : ThreeConnected J := by
  rintro U hu hn ⟨c,hc,hc',hcn⟩
  let B := J.verts.toFinset.filter (Touch J U)
  have mem (i) : i ∈ B ↔ Touch J U i :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨List.mem_toFinset.mpr (h.vert H.wf),h⟩⟩
  let V := U ∪ B
  have hB : B ⊆ J.verts.toFinset := filter_subset _ _
  have hV : V ⊆ J.verts.toFinset := union_subset hu hB
  have hcV : c ∉ V := by simp [V,hc',mem,hcn]
  have c₁ := H.cut U hu hn ⟨c,hc,hc'⟩
  have c₂ := H.cut V hV (hn.mono subset_union_left) ⟨c,hc,hcV⟩
  have three : 2 < B.card := by
    by_contra! hB'
    have sep : Disjoint (boundary J U) (boundary J V) := by
      apply disjoint_left.mpr
      intro i hi he
      obtain ⟨u,hu,w,hw,heq⟩ := witness hi
      have h₁ : u ∈ V := mem_union_left _ hu
      have h₂ : w ∈ V := mem_union_right _ ((mem _).mpr hw)
      have h' := cross_mem.mp he
      rcases heq with hh|hh <;> rw [hh] at h' <;> grind
    have touch (i) (hi : i ∈ boundary J U) : ∃ j ∈ B, J.Incident i j := by
      obtain ⟨u,_,w,hw,heq⟩ := witness hi
      exact ⟨w,(mem _).mpr hw,(incident_ends heq _).mpr (.inl rfl)⟩
    have sub : boundary J U ∪ boundary J V ⊆ B.biUnion (Peripheral.star J) := by
      intro i hi
      rw [mem_biUnion]
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨j,hj,he⟩ := touch i hi
        exact ⟨j,hj,mem_star.mpr he⟩
      obtain ⟨u,hu,w,hw,heq⟩ := witness hi
      have hout : w ∉ U := fun h' => hw.1 (mem_union_left _ h')
      have h₁ : u ∈ B := (mem_union.mp hu).resolve_left fun h' =>
        hw.1 (mem_union_right _ ((mem _).mpr ⟨hout,u,h',i,heq⟩))
      exact ⟨u,h₁,mem_star.mpr ((incident_ends heq _).mpr (.inr rfl))⟩
    have le := (card_le_card sub).trans card_biUnion_le
    have cubic (i) (hi : i ∈ B) : (Peripheral.star J i).card = 3 :=
      H.cubic _ (List.mem_toFinset.mp (hB hi))
    rw [card_union_of_disjoint sep,sum_congr rfl cubic,sum_const,smul_eq_mul] at le
    have threeU : (boundary J U).card = 3 := by omega
    choose f hf he using touch
    have small : (boundary J U).card ≤ B.card := by
      apply card_le_card_of_injOn (fun i => if h : i ∈ boundary J U then f i h else c)
      · intro i hi
        change i ∈ boundary J U at hi
        simp only [mem_coe,dite_eq_left hi]
        exact hf i hi
      intro i hi j hj heq
      change i ∈ boundary J U at hi
      change j ∈ boundary J U at hj
      simp only [dite_eq_left hi,dite_eq_left hj] at heq
      have hm := (mem _).mp (hf i hi)
      have hc' : c ≠ f i hi := fun h => hcn (h.symm ▸ hm)
      exact H.move_two hu hn threeU (hm.vert H.wf) hm.1
        ⟨c,hc,fun hh => (mem_insert.mp hh).elim hc' (fun h => hcV (mem_union_left _ h))⟩
        hi hj (he i hi) (heq.symm ▸ he j hj)
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card by omega)
  have hh : 1 < (B.erase i).card := by rw [card_erase_of_mem hi];omega
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hh
  exact ⟨i,j,k,(mem _).mp hi,(mem _).mp (mem_erase.mp hj).2,(mem _).mp (mem_erase.mp hk).2,
    (mem_erase.mp hj).1.symm,(mem_erase.mp hk).1.symm,hjk⟩

end Cubic3
end Gap.Adaptive
