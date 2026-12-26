import Gap.AdaptiveShortcut

/-! # A chordless cycle through a prescribed label of an even set -/
noncomputable section
namespace Gap.Adaptive.Shortcut
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
variable {J : MGraph} {k f : J.Edge} {A P : Finset J.Edge} {U : Finset ℕ}

lemma Smallest.chord (m : Smallest A k P) (h : J.WF) (hs : SimpleStars J)
    (hf : f ∈ A) (hx : 0 < degree P (J.ends f).1) (hy : 0 < degree P (J.ends f).2) :
    f ∈ P := by
  by_contra hn
  have hne := h.fst_ne_snd f
  have path : ∃ R ⊆ P, k ∉ R ∧ ∀ v, Odd (degree R v) ↔ J.Incident f v := by
    obtain ⟨Q,hQ,ho⟩ := m.reach h hx hy
    have hh (v) : Odd (degree Q v) ↔ J.Incident f v := by
      rw [ho,MGraph.Incident]
      grind
    by_cases hk : k ∈ Q
    · refine ⟨P \ Q,sdiff_subset,fun he => (mem_sdiff.mp he).2 hk,fun v => ?_⟩
      rw [← hh]
      have hd := diff_deg hQ v
      have ht := m.2.1.2 v
      rw [Nat.even_iff] at ht
      rw [Nat.odd_iff,Nat.odd_iff]
      omega
    exact ⟨Q,hQ,hk,hh⟩
  obtain ⟨R,hR,hk,ho⟩ := path
  have hr : f ∉ P \ R := fun h' => hn (mem_sdiff.mp h').1
  have small := m.2.2 (insert f (P \ R)) (insert_subset hf (sdiff_subset.trans m.1))
    (by
      refine ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨m.2.1.1,hk⟩),fun v => ?_⟩
      rw [insert_deg hr]
      have ht := ho v
      have hh := m.2.1.2 v
      have hd := diff_deg hR v
      rw [Nat.even_iff] at hh ⊢
      rw [Nat.odd_iff] at ht
      split <;> grind)
  rw [card_insert_of_notMem hr] at small
  have le : R.card ≤ 1 := by have := card_sdiff_add_card_eq_card hR; omega
  obtain ⟨i,hi,hi'⟩ := pos.mp (((ho _).mpr (Or.inl rfl)).pos)
  obtain ⟨j,hj,hj'⟩ := pos.mp (((ho _).mpr (Or.inr rfl)).pos)
  obtain rfl := card_le_one.mp le i hi j hj
  exact hn ((hs _ _ hne i f hi' hj' (Or.inl rfl) (Or.inr rfl)) ▸ hR hi)

def support (P : Finset J.Edge) := J.verts.toFinset.filter fun v => 0 < degree P v

lemma mem_support (h : J.WF) (v) : v ∈ support P ↔ 0 < degree P v := by
  refine ⟨fun hv => (mem_filter.mp hv).2,fun hv => mem_filter.mpr ⟨?_,hv⟩⟩
  obtain ⟨f,_,hi⟩ := pos.mp hv
  rw [List.mem_toFinset]
  rcases hi with rfl|rfl
  · exact h.fst_mem f
  · exact h.snd_mem f

lemma Smallest.induced (m : Smallest (internalLabels J U) k P)
    (h : Primitive J) (hs : SimpleStars J) :
    support P ⊆ U ∧ InducedRim J (support P) := by
  have sub : support P ⊆ U := by
    intro v hv
    obtain ⟨f,hf,hi⟩ := pos.mp ((mem_support h.wf v).mp hv)
    exact InducedRim.inside (m.1 hf) hi
  have eq : internalLabels J (support P) = P := by
    ext f
    simp only [internalLabels,mem_filter,mem_univ,true_and,mem_support h.wf]
    constructor
    · rintro ⟨hx,hy⟩
      exact m.chord h.wf hs (mem_filter.mpr ⟨mem_univ _,
        sub ((mem_support h.wf _).mpr hx),sub ((mem_support h.wf _).mpr hy)⟩) hx hy
    · intro hf
      exact ⟨pos.mpr ⟨f,hf,Or.inl rfl⟩,pos.mpr ⟨f,hf,Or.inr rfl⟩⟩
  refine ⟨sub,fun v hv => ?_⟩
  rw [eq,← degree_eq]
  have h₁ := (mem_support h.wf _).mp hv
  have h₂ := m.2.1.2 v
  have h₃ : degree P v ≤ 3 := by
    rw [← h.cubic v (List.mem_toFinset.mp (mem_filter.mp hv).1)]
    exact card_le_card (filter_subset_filter _ (subset_univ P))
  rw [Nat.even_iff] at h₂
  omega

theorem induced_of_even (h : Primitive J) (hs : SimpleStars J)
    (hP : P ⊆ internalLabels J U) (ht : Through k P) {v} (hi : J.Incident k v) :
    ∃ T ⊆ U, v ∈ T ∧ InducedRim J T := by
  let A := internalLabels J U
  let F := A.powerset.filter (Through k)
  have hne : F.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr hP,ht⟩⟩
  obtain ⟨Q,hQ,hmin⟩ := exists_min_image F card hne
  have m : Smallest A k Q := ⟨mem_powerset.mp (mem_filter.mp hQ).1,(mem_filter.mp hQ).2,
    fun R hr he => hmin _ (mem_filter.mpr ⟨mem_powerset.mpr hr,he⟩)⟩
  obtain ⟨ha,hb⟩ := m.induced h hs
  exact ⟨support Q,ha,(mem_support h.wf _).mpr (pos.mpr ⟨k,m.2.1.1,hi⟩),hb⟩

end Gap.Adaptive.Shortcut
