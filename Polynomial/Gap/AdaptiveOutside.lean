import Gap.AdaptiveOutputs

/-! # Labels away from the two cycles keep their orientation -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP Obstruction
open scoped Classical
variable {J : MGraph} {S T : Finset ℕ} {z c v u w : ℕ} {b : J.Edge} {r : ℕ → ℕ}

lemma inside_ends (S : Finset ℕ) (r : ℕ → ℕ) (f : J.Edge) :
    f ∈ internalLabels J S ↔ rear r f ∈ S ∧ front r f ∈ S := by
  have h := ends_oriented r f
  simp only [internalLabels,mem_filter,mem_univ,true_and]
  rcases h with h|h <;> rw [h]; exact by grind

namespace Plan
variable (P : Plan J z c S T) (x : Meet S z) (y : Fork T c) (A : Zones J b z c S T)
include A

lemma src_max (f : J.Edge) : front (P.rank x y) f ∈ S → rear (P.rank x y) f ∈ S := by
  intro hf
  by_contra hr
  exact (P.down x y A f).asymm (P.higher x y A hf hr
    (vertices A.kernel.wf (ends_oriented (P.rank x y) f)).1)

lemma dst_min (f : J.Edge) : rear (P.rank x y) f ∈ T ↔ f ∈ internalLabels J T := by
  rw [inside_ends T (P.rank x y)]
  refine ⟨fun hf => ⟨hf,?_⟩,And.left⟩
  by_contra hr
  exact (P.down x y A f).asymm (P.lower x y A hf hr
    (vertices A.kernel.wf (ends_oriented (P.rank x y) f)).2.1)

lemma not_last (f : J.Edge) : rear (P.rank x y) f ≠ c := by
  intro he
  obtain ⟨_,hv,hn⟩ := vertices A.kernel.wf (ends_oriented (P.rank x y) f)
  have h := P.down x y A f
  rw [he] at h hn
  exact h.asymm (P.extreme_low x y A hv hn.symm)

lemma first_iff (f : J.Edge) : rear (P.rank x y) f = z ↔ J.Incident f z := by
  rw [incident (P.rank x y)]
  have h : front (P.rank x y) f ≠ z := by
    intro he
    obtain ⟨hu,_,hn⟩ := vertices A.kernel.wf (ends_oriented (P.rank x y) f)
    have hh := P.down x y A f
    rw [he] at hh hn
    exact hh.asymm (P.extreme_high x y A hu hn)
  grind

lemma first_exits : (outgoing J (P.rank x y) z).card = 3 := by
  have he : outgoing J (P.rank x y) z = star J z := by
    ext f; rw [mem_out,mem_star,P.first_iff x y A]
  rw [he]
  exact A.kernel.cubic z (A.src_vert A.src_mem)

lemma fixed_order (hv : v ∉ S) (hw : v ∉ T) (hV : v ∈ J.verts) (hu : u ∈ J.verts)
    (hne : u ≠ v) : P.rank x y u < P.rank x y v ↔ P.h u < P.h v := by
  refine ⟨fun hh => ?_,P.monotone x y hu⟩
  by_contra! h
  rcases h.eq_or_lt with h|h
  · exact hne ((A.outside hv hw _).mp ((P.outer.eq _ (List.mem_toFinset.mpr hu)
      _ (List.mem_toFinset.mpr hV)).mp h.symm))
  exact hh.asymm (P.monotone x y hV h)

lemma fixed_rear (hv : v ∉ S) (hw : v ∉ T) (f : J.Edge) :
    rear (P.rank x y) f = v ↔ rear P.h f = v := by
  by_cases hi : J.Incident f v
  · obtain ⟨w,he⟩ := other_vertex hi
    obtain ⟨hv',hw',hne⟩ := vertices A.kernel.wf he
    have hh := P.fixed_order x y A hv hw hv' hw' hne.symm
    have hn := A.outside hv hw w
    have ht := P.outer.eq _ (List.mem_toFinset.mpr hw') _ (List.mem_toFinset.mpr hv')
    have hi' : P.h w ≠ P.h v := fun h => hne (hn.mp (ht.mp h)).symm
    have hk : P.rank x y w ≠ P.rank x y v := fun h => hne (P.injective x y A hw' hv' h).symm
    unfold rear
    rcases he with h|h <;> rw [h] <;> dsimp <;> split_ifs <;> grind
  · have hh := incident (P.rank x y) f v
    have ht := incident P.h f v
    grind

lemma fixed_exits (hv : v ∉ S) (hw : v ∉ T) :
    outgoing J (P.rank x y) v = outgoing J P.h v := by
  ext f; rw [mem_out,mem_out,P.fixed_rear x y A hv hw]

lemma middle_exits (hv : v ∉ S) (hw : v ∉ T) (hV : v ∈ J.verts) :
    (outgoing J (P.rank x y) v).card = 1 ∨ (outgoing J (P.rank x y) v).card = 2 := by
  have h₁ := (A.first _).mpr A.src_mem
  have h₂ := (A.last _).mpr A.dst_mem
  obtain ⟨⟨i,hi,f,hf,hl⟩,⟨j,hj,g,hg,hh⟩⟩ := P.outer.middle v (List.mem_toFinset.mpr hV)
    (by rw [h₁];exact mt (A.first _).mp hv) (by rw [h₂];exact mt (A.last _).mp hw)
    (fun w _ => (A.outside hv hw w).mp)
  rw [P.fixed_exits x y A hv hw]
  have lo : 0 < (outgoing J P.h v).card := card_pos.mpr ⟨f,mem_out.mpr (rear_eq hf hl)⟩
  have hg' : g ∈ star J v := mem_star.mpr ((incident_ends hg _).mpr (.inl rfl))
  have hn : rear P.h g ≠ v := by
    rw [rear_eq (show Joins g j v from Or.symm hg) hh]
    exact (vertices A.kernel.wf hg).2.2.symm
  have sub : outgoing J P.h v ⊆ (star J v).erase g := fun e he =>
    mem_erase.mpr ⟨fun heq => hn (heq ▸ mem_out.mp he),out_le he⟩
  have le := card_le_card sub
  rw [card_erase_of_mem hg',show (star J v).card = 3 from A.kernel.cubic _ hV] at le
  omega

lemma sizes (hV : v ∈ J.verts) (hz : v ≠ z) (hc : v ≠ c) :
    (outgoing J (P.rank x y) v).card = 1 ∨ (outgoing J (P.rank x y) v).card = 2 := by
  by_cases hs : v ∈ S
  · rw [P.src_exits x y A hs hz]; split <;> simp
  by_cases ht : v ∈ T
  · rw [P.dst_exits x y A ht hc]; split <;> simp
  exact P.middle_exits x y A hs ht hV

end Plan
end Gap.Adaptive.Peripheral
