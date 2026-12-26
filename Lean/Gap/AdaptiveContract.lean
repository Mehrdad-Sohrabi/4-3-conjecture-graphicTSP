import Gap.AdaptiveCut

/-! # Completion of a three-edge shore by a new hub

We retain the labels with at least one endpoint in the shore. Every
other endpoint of such a label is mapped to the hub. The map back to
original labels is explicit, including for boundary edges.
-/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {a : ℕ}

def touched (J : MGraph) (U : Finset ℕ) :=
  univ.filter fun f : J.Edge => (J.ends f).1 ∈ U ∨ (J.ends f).2 ∈ U

def rep (U : Finset ℕ) (a v : ℕ) := if v ∈ U then v else a

def graph (J : MGraph) (U : Finset ℕ) (a : ℕ) : MGraph where
  verts := (insert a U).toList
  edges := List.ofFn (fun i : Fin (Fintype.card ↥(touched J U)) =>
    let e := (Fintype.equivFin ↥(touched J U)).symm i
    (rep U a (J.ends e.val).1,rep U a (J.ends e.val).2))

def number (J : MGraph) (U : Finset ℕ) (a : ℕ) : ↥(touched J U) ≃ (graph J U a).Edge :=
  (Fintype.equivFin _).trans (finCongr (by simp [graph]))

def old (e : (graph J U a).Edge) : J.Edge := ((number J U a).symm e).val

lemma old_inj : Function.Injective (old (J:=J) (U:=U) (a:=a)) :=
  fun _ _ h => (number J U a).symm.injective (Subtype.ext h)

lemma old_mem (e : (graph J U a).Edge) : old e ∈ touched J U :=
  ((number J U a).symm e).property

lemma exists_old (a : ℕ) {f : J.Edge} (hf : f ∈ touched J U) :
    ∃ e : (graph J U a).Edge, old e = f :=
  ⟨number J U a ⟨f,hf⟩,by simp [old]⟩

lemma ends (e : (graph J U a).Edge) :
    (graph J U a).ends e =
    (rep U a (J.ends (old e)).1,rep U a (J.ends (old e)).2) := by
  obtain ⟨i,rfl⟩ := (number J U a).surjective e
  rw [show old (number J U a i) = i.val by simp [old]]
  simp only [MGraph.ends,graph,List.get_ofFn]
  change (rep U a (J.ends ((Fintype.equivFin ↥(touched J U)).symm (Fintype.equivFin _ i)).val).1,
    rep U a (J.ends ((Fintype.equivFin ↥(touched J U)).symm (Fintype.equivFin _ i)).val).2) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma mem_graph (v) : v ∈ (graph J U a).verts ↔ v = a ∨ v ∈ U := by simp [graph]

lemma mem_touch {f : J.Edge} : f ∈ touched J U ↔ (J.ends f).1 ∈ U ∨ (J.ends f).2 ∈ U := by
  simp [touched]

lemma wf (h : J.WF) (ha : a ∉ U) : (graph J U a).WF := by
  refine ⟨nodup_toList _,?_⟩
  intro p hp
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hp
  let e : (graph J U a).Edge := ⟨i,hi⟩
  have hh : (graph J U a).ends e = p := hi'
  have hn := h.fst_ne_snd (old e)
  have hh' := mem_touch.mp (old_mem e)
  rw [← hh,ends,mem_graph,mem_graph]
  simp only [rep]
  split_ifs <;> grind

lemma hub_incident (ha : a ∉ U) (e : (graph J U a).Edge) :
    (graph J U a).Incident e a ↔ old e ∈ boundary J U := by
  have := mem_touch.mp (old_mem e)
  rw [MGraph.Incident,ends,Cubic3.cross_mem]
  simp only [rep]
  split_ifs <;> grind

lemma local_incident (ha : a ∉ U) {v} (hv : v ∈ U) (e : (graph J U a).Edge) :
    (graph J U a).Incident e v ↔ J.Incident (old e) v := by
  rw [MGraph.Incident,MGraph.Incident,ends]
  simp only [rep]
  split_ifs <;> grind

lemma local_touch {v} (hv : v ∈ U) {f : J.Edge} (hf : J.Incident f v) : f ∈ touched J U := by
  rw [mem_touch]
  unfold MGraph.Incident at hf
  grind

lemma hub_degree (J : MGraph) (ha : a ∉ U) :
    (graph J U a).deg a = (boundary J U).card := by
  unfold MGraph.deg
  apply card_bij (fun e _ => old e)
  · exact fun e he => (hub_incident ha e).mp (mem_filter.mp he).2
  · exact fun _ _ _ _ h => old_inj h
  · intro f hf
    have ht : f ∈ touched J U := by
      rw [mem_touch]
      have := Cubic3.cross_mem.mp hf
      tauto
    obtain ⟨e,rfl⟩ := exists_old a ht
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,(hub_incident ha e).mpr hf⟩,rfl⟩

lemma local_degree (J : MGraph) (ha : a ∉ U) {v} (hv : v ∈ U) :
    (graph J U a).deg v = J.deg v := by
  unfold MGraph.deg
  apply card_bij (fun e _ => old e)
  · exact fun e he => mem_filter.mpr ⟨mem_univ _,(local_incident ha hv e).mp (mem_filter.mp he).2⟩
  · exact fun _ _ _ _ h => old_inj h
  · intro f hf
    obtain ⟨e,rfl⟩ := exists_old a (local_touch hv (mem_filter.mp hf).2)
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,(local_incident ha hv e).mpr (mem_filter.mp hf).2⟩,rfl⟩

lemma lift (J : MGraph) (ha : a ∉ U) {S : Finset ℕ} (hs : S ⊆ U) :
    (boundary (graph J U a) S).card = (boundary J S).card := by
  have eq (i) : rep U a i ∈ S ↔ i ∈ S := by
    unfold rep
    split
    · rfl
    rename_i h
    exact iff_of_false (mt (fun h => hs h) ha) (mt (fun h => hs h) h)
  have he (e : (graph J U a).Edge) : e ∈ boundary (graph J U a) S ↔ old e ∈ boundary J S := by
    simp only [Cubic3.cross_mem,ends,eq]
  apply card_bij (fun e _ => old e)
  · exact fun e => (he e).mp
  · exact fun _ _ _ _ h => old_inj h
  · intro f hf
    have ht : f ∈ touched J U := by
      rw [mem_touch]
      have := Cubic3.cross_mem.mp hf
      by_cases h : (J.ends f).1 ∈ S
      · exact .inl (hs h)
      exact .inr (hs (by tauto))
    obtain ⟨e,rfl⟩ := exists_old a ht
    exact ⟨e,(he e).mpr hf,rfl⟩

end Gap.Adaptive.Cut
