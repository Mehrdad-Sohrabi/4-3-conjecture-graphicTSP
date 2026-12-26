import Gap.AdaptiveTurns

/-! # Exit counts at ordinary vertices and at the two moving points -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP Shortcut Obstruction
open scoped Classical
variable {J : MGraph} {S T : Finset ℕ} {z c v u w : ℕ} {b : J.Edge} {r : ℕ → ℕ}

def star (J : MGraph) (v : ℕ) := univ.filter fun f : J.Edge => J.Incident f v
def rimStar (J : MGraph) (S : Finset ℕ) (v : ℕ) :=
  (internalLabels J S).filter fun f => J.Incident f v

lemma mem_star {f : J.Edge} : f ∈ star J v ↔ J.Incident f v := by simp [star]
lemma mem_rim {f : J.Edge} : f ∈ rimStar J S v ↔ f ∈ internalLabels J S ∧ J.Incident f v :=
  mem_filter
lemma rim_le : rimStar J S v ⊆ star J v := fun _ h => mem_star.mpr (mem_rim.mp h).2
lemma out_le : outgoing J r v ⊆ star J v :=
  fun f hf => mem_star.mpr ((incident r f v).mpr (.inl (mem_out.mp hf).symm))
lemma rim_two (H : InducedRim J S) (hv : v ∈ S) : (rimStar J S v).card = 2 :=
  (degree_eq _ v).trans (H _ hv)

lemma other_vertex {f : J.Edge} (hi : J.Incident f v) : ∃ w, Joins f v w := by
  rcases hi with h|h
  · exact ⟨(J.ends f).2,.inl (by rw [← h])⟩
  · exact ⟨(J.ends f).1,.inr (by rw [← h])⟩

lemma through {f : J.Edge} (hv : v ∈ S) (hw : w ∈ S) (hf : Joins f v w) : f ∈ rimStar J S v :=
  mem_rim.mpr ⟨by rcases hf with h|h <;> simp [internalLabels,h,hv,hw],
    (incident_ends hf _).mpr (.inl rfl)⟩

lemma single_inside {uRank : ℕ → ℕ} (H : InducedRim J S) (hv : v ∈ S) (hne : v ≠ z) (hne' : v ≠ c)
    (h : Numbered J S id z c uRank)
    (hc : ∀ i ∈ S, ∀ j ∈ S, r i < r j ↔ uRank i < uRank j) :
    ((rimStar J S v).filter fun f => rear r f = v).card = 1 := by
  obtain ⟨⟨i,hi,e,he,hlo⟩,⟨j,hj,f,hf,hhi⟩⟩ :=
    h.middle v hv hne hne' (fun _ _ h => h)
  have he' := rear_eq he ((hc i hi v hv).mpr hlo)
  have hf' := rear_eq (show Joins f j v from Or.symm hf) ((hc v hv j hj).mpr hhi)
  have lo : 0 < ((rimStar J S v).filter fun g => rear r g = v).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨through hv hi he,he'⟩⟩
  have hne'' : j ≠ v := by rintro rfl; omega
  have sub : (rimStar J S v).filter (fun g => rear r g = v) ⊆ (rimStar J S v).erase f := by
    intro g hg
    obtain ⟨hm,heq⟩ := mem_filter.mp hg
    exact mem_erase.mpr ⟨by grind,hm⟩
  have le := card_le_card sub
  rw [card_erase_of_mem (through hv hj hf),rim_two H hv] at le
  omega

namespace Plan
variable (P : Plan J z c S T) (x : Meet S z) (y : Fork T c) (A : Zones J b z c S T)
include A

lemma src_exits (hv : v ∈ S) (hn : v ≠ z) :
    (outgoing J (P.rank x y) v).card = if v = x.val then 1 else 2 := by
  let F := rimStar J S v
  let G := star J v \ F
  let D := F.filter fun f => rear (P.rank x y) f = v
  have hg : G.card = 1 := by
    rw [show G = star J v \ rimStar J S v from rfl,card_sdiff_of_subset rim_le,
      show (star J v).card = 3 from A.kernel.cubic _ (A.src_vert hv),rim_two A.start.induced hv]
  have sep : Disjoint G D := disjoint_left.mpr fun _ he he' =>
    (mem_sdiff.mp he).2 (mem_filter.mp he').1
  have eq : outgoing J (P.rank x y) v = G ∪ D := by
    ext f
    rw [mem_union]
    constructor
    · intro he
      by_cases hm : f ∈ F
      · exact .inr (mem_filter.mpr ⟨hm,mem_out.mp he⟩)
      · exact .inl (mem_sdiff.mpr ⟨out_le he,hm⟩)
    rintro (he|he)
    · obtain ⟨hf,hm⟩ := mem_sdiff.mp he
      obtain ⟨w,hw⟩ := other_vertex (mem_star.mp hf)
      have hout : w ∉ S := fun hi => hm (through hv hi hw)
      exact mem_out.mpr (rear_eq hw (P.higher x y A hv hout (vertices A.kernel.wf hw).2.1))
    · exact mem_out.mpr (mem_filter.mp he).2
  rw [eq,card_union_of_disjoint sep,hg]
  split
  · rename_i he
    have hd : D = ∅ := by
      refine eq_empty_of_forall_notMem (fun f hf => ?_)
      obtain ⟨hm,ht⟩ := mem_filter.mp hf
      obtain ⟨w,hw⟩ := other_vertex (mem_rim.mp hm).2
      have hw' := InducedRim.inside (mem_rim.mp hm).1 ((incident_ends hw w).mpr (.inr rfl))
      have hn' := (vertices A.kernel.wf hw).2.2
      have hl := (P.inner₁ x).low w hw' (show w ≠ x.val by grind)
      rw [← he] at hl
      exact hn' (ht.symm.trans (rear_eq (show Joins f w v from Or.symm hw)
        ((P.src_lt x y A hv hw').mpr hl)))
    simp [hd]
  · rename_i he
    have hd : D.card = 1 := single_inside A.start.induced hv hn he (P.inner₁ x)
      (fun _ hi _ hj => P.src_lt x y A hi hj)
    rw [hd]

lemma dst_exits (hv : v ∈ T) (hn : v ≠ c) :
    (outgoing J (P.rank x y) v).card = if v = y.val then 2 else 1 := by
  have H : InducedRim J T := by
    rcases A.finish with h|h
    · exact h.induced
    exact (hn (mem_singleton.mp (h ▸ hv))).elim
  have eq : outgoing J (P.rank x y) v =
      (rimStar J T v).filter (fun f => rear (P.rank x y) f = v) := by
    ext f
    refine ⟨fun hf => ?_,fun hf => mem_out.mpr (mem_filter.mp hf).2⟩
    obtain ⟨w,hw⟩ := other_vertex (mem_star.mp (out_le hf))
    have hw' : w ∈ T := by
      by_contra h'
      have he := rear_eq (show Joins f w v from Or.symm hw)
        (P.lower x y A hv h' (vertices A.kernel.wf hw).2.1)
      exact (vertices A.kernel.wf hw).2.2 ((mem_out.mp hf).symm.trans he)
    exact mem_filter.mpr ⟨through hv hw' hw,mem_out.mp hf⟩
  rw [eq]
  split
  · rename_i he
    rw [filter_true_of_mem, rim_two H hv]
    intro f hf
    obtain ⟨w,hw⟩ := other_vertex (mem_rim.mp hf).2
    have hw' := InducedRim.inside (mem_rim.mp hf).1 ((incident_ends hw w).mpr (.inr rfl))
    have hn' := (vertices A.kernel.wf hw).2.2
    have hl := (P.inner₂ y).high w hw' (show w ≠ y.val by grind)
    rw [← he] at hl
    exact rear_eq hw ((P.dst_lt x y A hw' hv).mpr hl)
  · rename_i he
    exact single_inside H hv he hn (P.inner₂ y) (fun _ hi _ hj => P.dst_lt x y A hi hj)

end Plan
end Gap.Adaptive.Peripheral
