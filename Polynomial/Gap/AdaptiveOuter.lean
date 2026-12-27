import Gap.AdaptiveInsert

/-! # Projecting the order of the complementary completion back to the original kernel -/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {u z c i : ℕ}

abbrev rest (J : MGraph) (U : Finset ℕ) := J.verts.toFinset \ U

lemma away (J : MGraph) (hu : u ∈ U) : u ∉ rest J U := fun h => (mem_sdiff.mp h).2 hu

lemma outside_kept (h : J.WF) {e : J.Edge} :
    e ∈ touched J (rest J U) ↔ e ∉ internalLabels J U := by
  simp only [mem_touch,rest,mem_sdiff,List.mem_toFinset,h.fst_mem e,h.snd_mem e,
    true_and,internalLabels,mem_filter,mem_univ];tauto

lemma rear_rep (r : ℕ → ℕ) (e : (graph J (rest J U) u).Edge) :
    rear r e = rep (rest J U) u (rear (r ∘ rep (rest J U) u) (old e)) := by
  simp only [rear,ends,Function.comp_apply]
  split <;> rfl

lemma rep_eq (hu : u ∈ U) (hi : i ∈ J.verts) :
    rep (rest J U) u i = u ↔ i ∈ U := by
  simp only [rep,rest,mem_sdiff,List.mem_toFinset,hi,true_and]
  split <;> grind

lemma rep_other (hu : u ∈ U) (hi : i ∈ rest J U) (v) :
    rep (rest J U) u v = i ↔ v = i := by
  have hn : u ≠ i := ne_of_mem_of_not_mem hu (mem_sdiff.mp hi).2
  unfold rep
  split <;> grind

lemma lift_count (hu : u ∈ U) (hi : i ∈ rest J U) (r : ℕ → ℕ) :
    (outgoing J (r ∘ rep (rest J U) u) i).card =
      (outgoing (graph J (rest J U) u) r i).card := by
  symm
  apply card_bij (fun e _ => old e)
  · intro e he
    rw [mem_out,rear_rep,rep_other hu hi] at he
    exact mem_out.mpr he
  · exact fun _ _ _ _ h => old_inj h
  · intro f hf
    have hm := local_touch hi (mem_star.mp (out_le hf))
    obtain ⟨e,rfl⟩ := exists_old u hm
    refine ⟨e,?_,rfl⟩
    rw [mem_out,rear_rep,rep_other hu hi]
    exact mem_out.mp hf

theorem exterior (h : Cubic3 J) (hu : u ∈ U) (hz : z ∈ rest J U)
    (R : Placement (graph J (rest J U) u) z (rep (rest J U) u c))
    (f : (graph J (rest J U) u).Edge)
    (hf : (graph J (rest J U) u).Incident f u)
    (hg : ∀ e, (graph J (rest J U) u).Incident e u →
      (rear R.rank e = u ↔ e = f ∧ c ∉ U))
    (ht : c ∈ U → J.Incident (old f) c) :
    ∃ k, Nonempty (Shell J U z c k (old f)) := by
  let W := rest J U
  let ρ := R.rank ∘ rep W u
  have hi := away J hu
  have equiv (e : (graph J W u).Edge) :
      (graph J W u).Incident e u ↔ old e ∈ boundary J U := by
    rw [hub_incident hi,boundary_complement h.wf]
  have hc := (equiv f).mp hf
  obtain ⟨k,hk,v,hv,he⟩ := Cubic3.witness hc
  have htarget (ht' : c ∈ U) : c = k :=
    ((incident_ends he c).mp (ht ht')).resolve_left (ne_of_mem_of_not_mem ht' hv.1)
  have hgate (e) (he : e ∈ boundary J U) : rear ρ e ∈ U ↔ e = old f ∧ c ≠ k := by
    obtain ⟨g,rfl⟩ := exists_old u ((outside_kept h.wf).mpr
      (InducedRim.outside (mem_filter.mp he).2))
    have hvr := (vertices h.wf (ends_oriented ρ (old g))).1
    have hh := hg g ((equiv g).mpr he)
    rw [rear_rep,rep_eq hu hvr] at hh
    rw [old_inj.eq_iff]
    exact hh.trans (and_congr_right (fun _ => not_congr ⟨htarget,fun he => he.symm ▸ hk⟩))
  refine ⟨k,⟨⟨ρ,(mem_sdiff.mp hz).2,hk,htarget,hc,(incident_ends he k).mpr (.inr rfl),
    ?_,?_,?_,?_,hgate,?_⟩⟩⟩
  · intro i hi
    have hi' : i ∉ W := away J hi
    have hk' : k ∉ W := away J hk
    simp [ρ,rep,hi',hk']
  · intro e he
    obtain ⟨g,rfl⟩ := exists_old u ((outside_kept h.wf).mpr he)
    have hb := R.down g
    simp only [front,rear,ends] at hb
    unfold ρ W
    simp only [Function.comp_apply]
    split at hb <;> omega
  · intro e
    by_cases hn : e ∈ touched J W
    · obtain ⟨g,rfl⟩ := exists_old u hn
      have hh := R.high g
      rw [rear_rep,rep_other hu hz,local_incident hi hz] at hh
      exact hh
    have ho : rear ρ e ≠ z := fun he =>
      hn (local_touch hz ((incident ρ e z).mpr (.inl he.symm)))
    exact iff_of_false ho (fun h' => hn (local_touch hz h'))
  · intro e he hn
    obtain ⟨g,rfl⟩ := exists_old u ((outside_kept h.wf).mpr he)
    apply R.low g
    rw [rear_rep,hn]
  · intro i hi' hm hz' hc'
    have him : i ∈ W := mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi',hm⟩
    unfold ρ
    rw [lift_count hu him]
    exact R.interior i ((mem_graph _).mpr (.inr him)) hz'
      (fun he => hc' ((rep_other hu him c).mp he.symm).symm)

end Gap.Adaptive.Cut
