import Gap.AdaptiveTwoRims

/-! # Deriving two-step arms from two disjoint induced cycles

Only induced degree two is needed. The vertex sets need not be
presented as ordered cycles or come with specified second spares.
-/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Obstruction
open scoped Classical
variable {J : MGraph} {b d e : J.Edge} {z c x y : ℕ} {S T : Finset ℕ}

def internalLabels (J : MGraph) (S : Finset ℕ) :=
  univ.filter fun f : J.Edge => (J.ends f).1 ∈ S ∧ (J.ends f).2 ∈ S

def InducedRim (J : MGraph) (S : Finset ℕ) : Prop :=
  ∀ v ∈ S, degIn J (· ∈ internalLabels J S) v = 2

namespace InducedRim

lemma inside (hm : b ∈ internalLabels J S) (hi : J.Incident b x) : x ∈ S := by
  obtain ⟨hl,hr⟩ := (mem_filter.mp hm).2
  rcases hi with rfl|rfl <;> assumption

lemma disjoint (J : MGraph) (h : Disjoint S T) :
    Disjoint (internalLabels J S) (internalLabels J T) := by
  exact disjoint_left.mpr fun _ hf hg =>
    disjoint_left.mp h (mem_filter.mp hf).2.1 (mem_filter.mp hg).2.1

lemma outside (hc : Crosses J S.toList b) : b ∉ internalLabels J S := by
  simp only [Crosses,mem_toList] at hc
  simp only [internalLabels,mem_filter]
  tauto

lemma other_outside (h : Disjoint S T) (hc : Crosses J S.toList b) :
    b ∉ internalLabels J T := by
  intro hb
  obtain ⟨hl,hr⟩ := (mem_filter.mp hb).2
  have h₁ := disjoint_left.mp h.symm hl
  have h₂ := disjoint_left.mp h.symm hr
  simp only [Crosses,mem_toList] at hc
  tauto

lemma cross (hb : Joins b z c) (hz : z ∈ S) (hc : c ∉ S) :
    Crosses J S.toList b := (cross_ends hb).mpr (iff_of_true hz hc)

lemma positive {F : J.Edge → Prop} (h : 0 < degIn J F x) :
    ∃ i, F i ∧ J.Incident i x := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  exact ⟨i,(mem_filter.mp hi).2⟩

lemma double {F : J.Edge → Prop} (h : 1 < degIn J F x) :
    ∃ i, (F i ∧ J.Incident i x) ∧ ∃ j, (F j ∧ J.Incident j x) ∧ i ≠ j := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp h
  exact ⟨i,(mem_filter.mp hi).2,j,(mem_filter.mp hj).2,hne⟩

variable (H : InducedRim J S)
include H

lemma even (v : ℕ) : Even (degIn J (· ∈ internalLabels J S) v) := by
  by_cases hv : v ∈ S
  · rw [H _ hv]; exact even_two
  have ht : degIn J (· ∈ internalLabels J S) v = 0 := by
    by_contra! hn
    obtain ⟨e,he,hi⟩ := positive (Nat.pos_of_ne_zero hn)
    exact hv (inside he hi)
  rw [ht]; exact Even.zero

lemma follow (hz : z ∈ S) (f : J.Edge) :
    ∃ x ∈ S, ∃ a ∈ internalLabels J S, a ≠ f ∧ Joins a z x := by
  have ht : 1 < degIn J (· ∈ internalLabels J S) z := by rw [H z hz]; decide
  obtain ⟨a,ha,a',ha',hne⟩ := double ht
  have aux (i) (hi : i ∈ internalLabels J S ∧ J.Incident i z) (hn : i ≠ f) :
      ∃ x ∈ S, ∃ j ∈ internalLabels J S, j ≠ f ∧ Joins j z x := by
    obtain ⟨hl,hr⟩ := (mem_filter.mp hi.1).2
    rcases hi.2 with h|h
    · exact ⟨_,hr,i,hi.1,hn,Or.inl (by rw [← h])⟩
    · exact ⟨_,hl,i,hi.1,hn,Or.inr (by rw [← h])⟩
  by_cases he : a = f
  · exact aux a' ha' (by grind)
  exact aux a ha he

lemma verts (h : J.WF) (v : ℕ) (hv : v ∈ S) : v ∈ J.verts := by
  have ht : 0 < degIn J (· ∈ internalLabels J S) v := by rw [H v hv]; decide
  obtain ⟨a,_,ha⟩ := positive ht
  rcases ha with rfl|rfl
  · exact h.fst_mem _
  · exact h.snd_mem _

lemma spare (h : Primitive J) (hy : y ∈ S) :
    ∃ d, Crosses J S.toList d ∧ J.Incident d y := by
  have hh := TwoThirds.degIn_not_add (K := J) (· ∈ internalLabels J S) y
  rw [H y hy,h.cubic y (H.verts h.wf y hy)] at hh
  have hs : 0 < degIn J (fun f => ¬ f ∈ internalLabels J S) y := by omega
  obtain ⟨d,hn,hi⟩ := positive hs
  refine ⟨d,?_,hi⟩
  simp only [internalLabels,mem_filter,mem_univ,true_and] at hn
  simp only [Crosses,mem_toList]
  unfold MGraph.Incident at hi
  grind

lemma arm (h : Primitive J) (hs : SimpleStars J) (hb : Joins b z c)
    (hz : z ∈ S) (hc : c ∉ S) :
    ∃ d, b ≠ d ∧ Crosses J S.toList d ∧ SecondSpare b d ∧
      ∀ e, e ∉ internalLabels J S → ∃ P : Arm b d e z, P.rim = internalLabels J S := by
  obtain ⟨x,hx,a,ha,_,ha'⟩ := H.follow hz b
  obtain ⟨y,hy,m,hm,hne,hm'⟩ := H.follow hx a
  have hn : y ≠ z := by
    rintro rfl
    exact hne (hs x y (vertices h.wf hm').2.2 m a
      ((incident_ends hm' _).mpr (.inl rfl)) ((incident_ends hm' _).mpr (.inr rfl))
      ((incident_ends ha' _).mpr (.inr rfl)) ((incident_ends ha' _).mpr (.inl rfl)))
  obtain ⟨d,hd,hd'⟩ := H.spare h hy
  have hbd : b ≠ d := by
    rintro rfl
    rcases (incident_ends hb _).mp hd' with he|he
    · exact hn he
    · exact hc (he ▸ hy)
  have hb' := outside (cross hb hz hc)
  have ho := outside hd
  refine ⟨d,hbd,hd,⟨hbd,z,x,y,(incident_ends hb _).mpr (.inl rfl),hd',
    ⟨a,ne_of_mem_of_not_mem ha hb',ne_of_mem_of_not_mem ha ho,ha'⟩,
    ⟨m,ne_of_mem_of_not_mem hm hb',ne_of_mem_of_not_mem hm ho,hm'⟩⟩,?_⟩
  intro e he
  exact ⟨⟨_,a,m,x,y,ha',hm',hd',ha,hm,hb',ho,he,H.even⟩,rfl⟩

end InducedRim
end Gap.Adaptive
