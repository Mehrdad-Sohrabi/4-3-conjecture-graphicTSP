import Gap.AdaptivePairGraph

/-! # Lifting cuts of the completed shore and retaining a three-edge-connected set -/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {b g : J.Edge} {i : ℕ} {S A : Finset ℕ}

/-- Any three or more vertices which no two-edge cut separates
suffice to get the strict saving. The branch vertices of a subdivision
of the complete four-vertex graph are one source of such a set. -/
def Robust (J : MGraph) (A : Finset ℕ) :=
  A ⊆ J.verts.toFinset ∧ 3 ≤ A.card ∧
    ∀ S : Finset ℕ, ∀ i ∈ A, ∀ j ∈ A, i ∈ S → j ∉ S → 3 ≤ (boundary J S).card

def Strong (J : MGraph) := ∃ A, Robust J A

namespace Side
variable (L : Side J)

lemma local_cross (h : J.WF) (hs : S ⊆ L.U) (ha : L.a ∉ S) (hg : g ∈ boundary J S) :
    g ∈ L.internal ∨ g = L.f := by
  obtain ⟨i,hi,j,_,he⟩ := Cubic3.witness hg
  rcases L.local_cases h (hs hi) ((incident_ends he i).mpr (.inr rfl)) with h|h|h
  · exact Or.inl h
  · exact (ha (h.2 ▸ hi)).elim
  exact Or.inr h.1

lemma ship_cross (h : J.WF) (hs : S ⊆ L.U) (ha : L.a ∉ S) (hg : g ∈ boundary J S) :
    L.ship g ∈ boundary L.graph S := by
  rcases L.local_cross h hs ha hg with hi|rfl
  · rw [Cubic3.cross_mem,L.ship_ends hi]
    exact Cubic3.cross_mem.mp hg
  rw [L.ship_f,Cubic3.cross_mem,L.ends_link]
  rw [cross L.dy] at hg
  have hd := hg.mpr (fun he => L.y_out (hs he))
  simp [ha,hd]

lemma link_cross (hs : S ⊆ L.U) (ha : L.a ∉ S) (hg : L.link ∈ boundary L.graph S) :
    L.f ∈ boundary J S := by
  rw [Cubic3.cross_mem,L.ends_link] at hg
  rw [cross L.dy]
  have hy : L.y ∉ S := fun he => L.y_out (hs he)
  simp only [ha,false_iff,not_not] at hg
  simp [hg,hy]

lemma lift (h : J.WF) (hs : S ⊆ L.U) (ha : L.a ∉ S) :
    (boundary J S).card = (boundary L.graph S).card := by
  apply card_bij (fun f _ => L.ship f)
  · exact fun _ hg => L.ship_cross h hs ha hg
  · intro e he f hf hef
    rcases L.local_cross h hs ha he with he'|rfl
    · exact ((L.ship_inj he').mp hef.symm).symm
    rcases L.local_cross h hs ha hf with hf'|rfl
    · exact (L.ship_inj hf').mp hef
    rfl
  intro f hf
  rcases L.cases_label f with rfl|⟨e,rfl⟩
  · exact ⟨_,L.link_cross hs ha hf,L.ship_f⟩
  rw [Cubic3.cross_mem,L.ends_keep] at hf
  exact ⟨e.val,Cubic3.cross_mem.mpr hf,L.ship_keep e⟩

lemma lower (h : Valid b) (hb : b ∈ L.internal) (hs : Proper L.graph S) (ha : L.a ∉ S) :
    2 ≤ ((boundary L.graph S).erase (L.ship b)).card := by
  have hsu : S ⊆ L.U := L.verts ▸ hs.1
  obtain ⟨i,hi,hn⟩ := hs.2.2
  have hh := h.lower S ⟨hsu.trans L.sub,hs.2.1,i,
    List.mem_toFinset.mp (L.sub ((L.mem _).mp hi)),hn⟩
  have he : L.ship b ∈ boundary L.graph S ↔ b ∈ boundary J S := by
    rw [Cubic3.cross_mem,L.ship_ends hb,Cubic3.cross_mem]
  by_cases hc : b ∈ boundary J S
  · rw [card_erase_of_mem (he.mpr hc),← L.lift h.wf hsu ha]
    rwa [card_erase_of_mem hc] at hh
  rw [erase_eq_of_notMem (mt he.mp hc),← L.lift h.wf hsu ha]
  rwa [erase_eq_of_notMem hc] at hh

lemma valid (h : Valid b) (hb : b ∈ L.internal) : Valid (L.ship b) := by
  refine ⟨L.regular h,?_⟩
  intro S hs
  by_cases ha : L.a ∈ S
  · obtain ⟨i,hi,hn⟩ := hs.2.2
    rw [← boundary_complement (L.wf h)]
    exact L.lower h hb ⟨sdiff_subset,⟨i,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi,hn⟩⟩,
      L.a,(L.mem _).mpr L.left,fun he => (mem_sdiff.mp he).2 ha⟩
      (fun he => (mem_sdiff.mp he).2 ha)
  exact L.lower h hb hs ha

lemma side_core (hr : Robust J A) : A ⊆ L.U ∨ A ⊆ L.W := by
  by_cases h : A ⊆ L.U
  · exact Or.inl h
  obtain ⟨j,hj,hj'⟩ := not_subset.mp h
  right
  intro i hi
  rw [L.complement _ (List.mem_toFinset.mp (hr.1 hi))]
  intro hi'
  have := hr.2.2 L.U i hi j hj hi' hj'
  rw [L.card] at this
  contradiction

lemma core (h : Valid b) (hr : Robust J A) (hsub : A ⊆ L.U) : Strong L.graph := by
  refine ⟨A,L.verts.symm ▸ hsub,hr.2.1,?_⟩
  intro S i hi j hj hi' hj'
  have adjust : boundary L.graph S = boundary L.graph (S ∩ L.U) := by
    ext g
    have h₁ := (L.mem _).mp ((L.wf h).fst_mem g)
    have h₂ := (L.mem _).mp ((L.wf h).snd_mem g)
    simp [Cubic3.cross_mem,h₁,h₂]
  rw [adjust]
  by_cases ha : L.a ∈ S ∩ L.U
  · rw [← boundary_complement (L.wf h),L.verts,
      ← L.lift h.wf sdiff_subset (fun he => (mem_sdiff.mp he).2 ha)]
    exact hr.2.2 _ j hj i hi
      (mem_sdiff.mpr ⟨hsub hj,fun he => hj' (mem_inter.mp he).1⟩)
      (fun he => (mem_sdiff.mp he).2 (mem_inter.mpr ⟨hi',hsub hi⟩))
  rw [← L.lift h.wf inter_subset_right ha]
  exact hr.2.2 _ i hi j hj (mem_inter.mpr ⟨hi',hsub hi⟩) (fun he => hj' (mem_inter.mp he).1)

end Side
end Gap.Adaptive.Policy
