import Gap.EarTrunkRun

/-! # Transferring a local bypass and degree bounds to the physical wiring -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K T U D : Finset C.Piece} {side : Edge C.packing G → Bool} {B J : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}


abbrev rooted (C : Cover G) (o : C.Piece) :=
  Layer.retain C.exterior (prescribed C.packing) Contraction.Plain o

variable (o : C.Piece)

def RootedAt (k : C.Piece) :=
  X.Down k ∧ 1 ≤ (X.outs k).card ∧ (X.outs k).card ≤ 2 ∧
  ((X.outs k).card = 2 →
    Layer.Frame.costly C.exterior (prescribed C.packing) (rooted C o) k →
    X.Through k ∨ (¬C.Ordinary k ∧ ¬Contraction.Plain k ∧ X.Separate k))

lemma RootedAt.good {X : Wiring C.packing G} {o k : C.Piece} (h : X.RootedAt o k) : X.GoodAt k := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun hh hh' => h.2.2.2 hh ?_⟩
  exact hh'.imp_left fun hn ha => hn (ha.imp_right fun ⟨j,hj,_⟩ => ⟨j,hj⟩)

def RootedGroup (U : Finset C.Piece) :=
  ∃ S ⊆ U, X.Paid S ∧ ∀ k ∈ U, k ∉ S → X.RootedAt o k

lemma RootedGroup.good {X : Wiring C.packing G} {o : C.Piece} (h : X.RootedGroup o U) : X.GoodGroup U := by
  obtain ⟨S,hs,hp,ht⟩ := h
  exact ⟨S,hs,hp,fun i hi hh => (ht i hi hh).good⟩

variable {W E : Type} [Fintype W] [Fintype E] {r : C.Piece}
  {P : Layer.Plan C.exterior K D side (rooted C o) (prescribed C.packing) r}
  (Y : Layer.Frame P W E)

lemma trunk_group (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hD : D ⊆ K) (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (hc : X.Control Y.used Y.labels)
    (hd : ∀ i, X.rank (Y.stop i) < X.rank (Y.start i)) : X.RootedGroup o Y.used := by
  let d (i : Y.Index) : ↥X.labels := ⟨Y.edge i,hc.1 (Y.edge_mem i)⟩
  let w (i : Y.Index) : X.Wire := .inr (d i)
  have he (i : Y.Index) : part C.packing (X.a (w i)) = Y.start i ∧ part C.packing (X.b (w i)) = Y.stop i :=
    X.external _ (Y.joins_edge i) (hd i)
  have mem (x) (hx : x ∈ Y.used) (e) : e ∈ X.outs x ↔ ∃ i, w i = e ∧ Y.start i = x := by
    constructor
    · intro h
      obtain ⟨b,rfl,hb⟩ := X.outgoing_label _ h
      obtain ⟨i,hi⟩ := Y.has_label (hc.2 b (by rw [hb];exact hx))
      have hw : w i = .inr b := congrArg Sum.inr (Subtype.ext hi)
      exact ⟨_,hw,(he i).1.symm.trans (by rw [hw];exact hb)⟩
    rintro ⟨i,rfl,rfl⟩
    exact (X.outgoing_iff _).mpr (he i).1
  refine ⟨∅,empty_subset _,X.paid_of (by simp),?_⟩
  intro k hm _
  let u : ↥D := ⟨k,Y.used_sub hm⟩
  obtain ⟨e,he'⟩ := Y.below u hm
  have he₀ : w e ∈ X.outs k := (mem _ hm _).mpr ⟨e,rfl,he'⟩
  refine ⟨?_,card_pos.mpr ⟨_,he₀⟩,?_,?_⟩
  · intro f ha hb
    obtain ⟨i,rfl,_⟩ := (mem _ hm f).mp (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
    unfold level
    rw [(he i).1,(he i).2]
    exact hd i
  · have h1 : ((X.outs k).erase (w e)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨i,rfl,hi⟩ := (mem _ hm a).mp (mem_erase.mp ha).2
      obtain ⟨j,rfl,hj⟩ := (mem _ hm b).mp (mem_erase.mp hb).2
      exact congrArg w (Y.two e i j u he' hi hj (fun h => (mem_erase.mp ha).1 (congrArg w h.symm))
        (fun h => (mem_erase.mp hb).1 (congrArg w h.symm)))
    rw [card_erase_of_mem he₀] at h1
    omega
  intro h2 hcost
  have hn : 0 < ((X.outs k).erase (w e)).card := by rw [card_erase_of_mem he₀,h2];decide
  obtain ⟨f,hf⟩ := card_pos.mp hn
  obtain ⟨j,rfl,hj⟩ := (mem _ hm f).mp (mem_erase.mp hf).2
  have hkept := Y.pair_kept e j (fun h => (mem_erase.mp hf).1 (congrArg w h.symm)) u he' hj
  obtain ⟨a,b,ha,hb,ht⟩ := Y.bypass_pair hk hD hp hy hc.1 u hkept hcost
  left
  refine ⟨d a,d b,(he a).1.trans ha,(he b).2.trans hb,?_⟩
  change X.Away k (part C.packing (X.b (w a))) (part C.packing (X.a (w b)))
  rw [(he a).2,(he b).1]
  intro S hS
  exact ht (· ∈ S) (fun a ha => hS ⟨a,ha⟩)

lemma rooted_join (hu : U ⊆ T) (h : X.RootedGroup o U) (h' : X.RootedGroup o (T \ U)) :
    X.RootedGroup o T := by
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

lemma sorted_rooted (hs : Layer.Sorted (prescribed C.packing) (rooted C o) C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (he : ∀ i ∈ U, ∀ j ∉ T, X.rank j < X.rank i)
    (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T) : X.RootedGroup o U := by
  cases hs with
  | tree Y hD hd => exact X.trunk_group o Y hk hD hp hy hc hd
  | ear hs hm =>
    obtain ⟨hh,h⟩ := X.ranked_classified hs hc he hk
    refine ⟨_,filter_subset _ _,hh,?_⟩
    intro k hu hn
    have ho : ¬C.Ordinary k := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
    have hp : ¬Contraction.Plain k := fun h => hm _ hu (.inl h)
    obtain ⟨hd,h₁,h₂⟩ := h k hu ho
    exact ⟨hd,h₁,h₂,fun _ _ => .inr ⟨ho,hp,X.separate_ranked hs hc k hu ho hp⟩⟩

lemma control_rooted (hc : X.Control T (B ∪ J)) (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hs : Layer.Stage (prescribed C.packing) (rooted C o) C.mixed K U B old new)
    (ht : Layer.Ordered (prescribed C.packing) (rooted C o) C.mixed X.labels X.rank (T \ U) new J) :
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

theorem ordered_rooted (ht : Layer.Ordered (prescribed C.packing) (rooted C o) C.mixed X.labels X.rank T old B)
    (hc : X.Control T B) (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T) : X.RootedGroup o T := by
  induction ht with
  | done => exact ⟨∅,Subset.rfl,X.paid_of (by simp),by simp⟩
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_rooted o hc hk hs ht
    refine X.rooted_join o (hs.sub.trans hk.sub_compl)
      (X.sorted_rooted o hr h₁ he hk hp hy) (ih h₂ (Layer.advance hp hk hs h₁.1) ?_)
    obtain ⟨y,hy⟩ := hy
    exact ⟨y,by simp [hy]⟩

lemma sorted_root_outlet (hs : Layer.Sorted (prescribed C.packing) (rooted C o) C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (he : ∀ i ∈ U, ∀ j ∉ T, X.rank j < X.rank i)
    (hk : Private (Separation.graph C.exterior) Tᶜ K) : ∀ i ∈ U, X.Outlet i := by
  cases hs with
  | tree Y hD hd =>
    intro k hm
    obtain ⟨i,hi⟩ := Y.below ⟨k,Y.used_sub hm⟩ hm
    let e : ↥X.labels := ⟨Y.edge i,hc.1 (Y.edge_mem _)⟩
    refine ⟨?_,card_pos.mpr ⟨.inr e,(X.outgoing_iff _).mpr ((X.external _ (Y.joins_edge i) (hd i)).1.trans hi)⟩⟩
    intro f ha hb
    obtain ⟨d,rfl,hk⟩ := X.outgoing_label k (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
    obtain ⟨j,hj⟩ := Y.has_label (hc.2 d (hk.symm ▸ hm))
    have hj' : d = ⟨Y.edge j,hc.1 (Y.edge_mem _)⟩ := Subtype.ext hj.symm
    rw [hj']
    obtain ⟨h₁,h₂⟩ := X.external (hc.1 (Y.edge_mem j)) (Y.joins_edge j) (hd j)
    change X.rank (part C.packing (X.stop _)) < X.rank (part C.packing (X.start _))
    rw [h₁,h₂];exact hd _
  | ear hs hm => exact X.ranked_outlet hs hc he hk

theorem ordered_root_outlet (ht : Layer.Ordered (prescribed C.packing) (rooted C o) C.mixed X.labels X.rank T old B)
    (hc : X.Control T B) : ∀ i ∈ T, X.Outlet i := by
  induction ht with
  | done => simp
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_rooted o hc hk hs ht
    intro i hi
    by_cases h : i ∈ U
    · exact X.sorted_root_outlet o hr h₁ he hk _ h
    exact ih h₂ _ (mem_sdiff.mpr ⟨hi,h⟩)


end Gap.Ear.Wiring
