import Gap.EarLayerWiring

/-! # Simultaneous prices on all ordinary ear centers and bypasses -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K T U D : Finset C.Piece} {side : Edge C.packing G → Bool} {B J : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}


lemma good_join (hu : U ⊆ T) (h : X.GoodGroup U) (h' : X.GoodGroup (T \ U)) :
    X.GoodGroup T := by
  obtain ⟨S,hs,hp,hq⟩ := h
  obtain ⟨R,hr,hrp,hrq⟩ := h'
  refine ⟨S ∪ R,union_subset (hs.trans hu) (hr.trans sdiff_subset),X.paid_join hp ?_
    subset_union_left,?_⟩
  · have he : (S ∪ R) \ S = R := by
      ext i
      simp only [mem_sdiff,mem_union]
      have h : i ∈ R → i ∉ S := fun hh h' => (mem_sdiff.mp (hr hh)).2 (hs h')
      tauto
    rwa [he]
  intro i hi hn
  by_cases hm : i ∈ U
  · exact hq _ hm (fun hh => hn (mem_union_left _ hh))
  exact hrq _ (mem_sdiff.mpr ⟨hi,hm⟩) (fun hh => hn (mem_union_right _ hh))

lemma sorted_group (hs : Layer.Sorted (prescribed C.packing) C.mandatory C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (he : ∀ i ∈ U, ∀ j ∉ T, X.rank j < X.rank i)
    (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T) : X.GoodGroup U := by
  cases hs with
  | tree Y hD hd => exact X.frame_group Y hk hD hp hy hc hd
  | ear hs hm =>
    obtain ⟨hh,h⟩ := X.ranked_classified hs hc he hk
    refine ⟨_,filter_subset _ _,hh,?_⟩
    intro k hu hn
    have ho : ¬C.Ordinary k := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
    have hp : ¬Contraction.Plain k := fun h => hm _ hu (.inl h)
    obtain ⟨hd,h₁,h₂⟩ := h k hu ho
    exact ⟨hd,h₁,h₂,fun _ _ => .inr ⟨ho,hp,X.separate_ranked hs hc k hu ho hp⟩⟩

lemma control_stage (hc : X.Control T (B ∪ J)) (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hs : Layer.Stage (prescribed C.packing) C.mandatory C.mixed K U B old new)
    (ht : Layer.Ordered (prescribed C.packing) C.mandatory C.mixed X.labels X.rank (T \ U) new J) :
    X.Control U B ∧ X.Control (T \ U) J := by
  have hw := hs.within.enlarge hs.sub hk
  refine ⟨⟨subset_union_left.trans hc.1,?_⟩,subset_union_right.trans hc.1,?_⟩
  · intro d hd
    rcases mem_union.mp (hc.2 d (hk.sub_compl (hs.sub hd))) with hb|hh
    · exact hb
    have hi := ht.run.incident _ hh
    have hd' : part C.packing (X.start d) ∉ T \ U := by simp [hd]
    have he := X.directed d
    have hj : part C.packing (X.stop d) ∈ T \ U := by unfold Ends.joins at he; grind
    exact ((X.lower d).not_gt (ht.above _ hj _ hd')).elim
  intro d hd
  rcases mem_union.mp (hc.2 d (mem_sdiff.mp hd).1) with hb|hh
  · have he := X.directed d
    have he' := hw.early hb
    unfold Ends.joins at he
    grind
  exact hh

theorem ordered_group (ht : Layer.Ordered (prescribed C.packing) C.mandatory C.mixed X.labels X.rank T old B)
    (hc : X.Control T B) (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T) : X.GoodGroup T := by
  induction ht with
  | done => exact ⟨∅,Subset.rfl,X.paid_of (by simp),by simp⟩
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_stage hc hk hs ht
    refine X.good_join (hs.sub.trans hk.sub_compl)
      (X.sorted_group hr h₁ he hk hp hy) (ih h₂ (Layer.advance hp hk hs h₁.1) ?_)
    obtain ⟨y,hy⟩ := hy
    exact ⟨y,by simp [hy]⟩

end Gap.Ear.Wiring
