import Gap.AdaptiveChordless

/-! # One movable path, or a disjoint induced rim at the sink

If the source cannot always save by itself, a perfect matching covers
all of its spares. Outside the source its complement is even of degree
two. A shortest even subset at the sink supplies the second induced rim.
-/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Shortcut
open scoped Classical
variable {J : MGraph} {b : J.Edge} {S : Finset ℕ}
    {X Y : Type} {C : X → Turn J} {M : J.Edge → Prop} {z c : ℕ}

theorem InducedRim.outside_cycle (H : InducedRim J S)
    (h : Primitive J) (hs : SimpleStars J) (hb : Joins b z c)
    (hz : z ∈ S) (hc : c ∉ S) (hM : IsPerfectMatching J M)
    (hall : ¬ OtherSpare S b (fun f => ¬ M f)) :
    ∃ T, Disjoint S T ∧ c ∈ T ∧ InducedRim J T := by
  have hmb : M b := by_contra fun hn => hall (H.absent h (InducedRim.cross hb hz hc) hM hn)
  have hkeep (f) (hf : ¬ M f) : (J.ends f).1 ∈ S ↔ (J.ends f).2 ∈ S := by
    have hn : f ≠ b := fun he => hf (he.symm ▸ hmb)
    have ht : ¬ Crosses J S.toList f := fun ht => hall ⟨f,ht,hn,hf⟩
    simp only [Crosses,mem_toList] at ht
    tauto
  let U := J.verts.toFinset \ S
  let P := (internalLabels J U).filter (fun f => ¬ M f)
  have sub : P ⊆ internalLabels J U := filter_subset _ _
  have two (v) (hv : v ∈ U) : degree P v = 2 := by
    obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
    have hdeg := TwoThirds.degIn_not_add (K := J) M v
    rw [hM v (List.mem_toFinset.mp hv'),h.cubic v (List.mem_toFinset.mp hv')] at hdeg
    have heq : degree P v = degIn J (fun f => ¬ M f) v := by
      unfold degree degIn
      congr 1
      ext f
      have h₁ := h.wf.fst_mem f
      have h₂ := h.wf.snd_mem f
      have hh := hkeep f
      simp only [P,internalLabels,mem_filter,mem_univ,true_and,U,mem_sdiff,
        List.mem_toFinset,h₁,h₂,MGraph.Incident]
      grind
    omega
  have even (v) : Even (degree P v) := by
    by_cases hv : v ∈ U
    · rw [two v hv]; exact even_two
    have zero : degree P v = 0 := by
      by_contra! hn
      obtain ⟨f,hf,hi⟩ := pos.mp (Nat.pos_of_ne_zero hn)
      exact hv (InducedRim.inside (sub hf) hi)
    rw [zero]; exact Even.zero
  have hc' : c ∈ U := mem_sdiff.mpr ⟨List.mem_toFinset.mpr (Obstruction.vertices h.wf hb).2.1,hc⟩
  obtain ⟨k,hk,hi⟩ := pos.mp (show 0 < degree P c by rw [two _ hc']; decide)
  obtain ⟨T,hT,hcT,K⟩ := induced_of_even h hs sub ⟨hk,even⟩ hi
  exact ⟨T,disjoint_left.mpr (fun _ hv hw => (mem_sdiff.mp (hT hw)).2 hv),hcT,K⟩

theorem InducedRim.alternative (H : InducedRim J S) (a : CoversSpares C b S)
    (h : Primitive J) (hs : SimpleStars J) (hb : Joins b z c) (hz : z ∈ S) (hc : c ∉ S) :
    (∀ M, IsPerfectMatching J M → ∃ x, ¬ M (C x).spare) ∨
    ∃ T, Disjoint S T ∧ c ∈ T ∧ InducedRim J T := by
  by_cases hn : ∀ M, IsPerfectMatching J M → ∃ x, ¬ M (C x).spare
  · exact .inl hn
  push Not at hn
  obtain ⟨M,hM,hm⟩ := hn
  right
  apply H.outside_cycle h hs hb hz hc hM
  rintro ⟨f,hf,hne,hn⟩
  obtain ⟨x,rfl⟩ := a f hf hne
  exact hn (hm x)

end Gap.Adaptive
