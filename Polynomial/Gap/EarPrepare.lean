import Gap.EarUseful

/-! # Numbering a watched trace on the actual physical labels -/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {D K T U : Finset C.Piece}
  {B J F : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}

def placed (C : Cover G) (F : Finset (Edge C.packing G))
    (H : noBridge (startF C.exterior F) (stopF C.exterior F))
    (r : C.Piece → ℕ) : Wiring C.packing G := ⟨F,r,C.packing_host,H⟩

lemma Course.descend {q : ↥D} {s : Edge C.packing G → Bool} (L : Course C.exterior K D s q)
    (hk : Private (Separation.graph C.exterior) Tᶜ K) {r : C.Piece → ℕ}
    (hl : ∀ i ∈ L.used, ∀ j ∈ L.used, (r i < r j ↔ L.height i < L.height j))
    (he : ∀ i ∈ L.used, ∀ j ∉ T, r j < r i) : ∀ i, r (L.head i) < r (L.tail i) := by
  intro i
  by_cases hh : L.head i ∈ K
  · exact (hl _ (L.head_used i hh) _ (L.tail_mem i)).mpr (L.height_down i)
  exact he _ (L.tail_mem _) _ (L.head_early hk i hh)

lemma Watched.prepare (hg : TwoConnected G)
    (hw : Watched Contraction.Plain C.mixed K old new U B)
    (hk : Private (Separation.graph C.exterior) Tᶜ K) (hs : Step C.mixed K U B old new)
    (hp : Prior C.exterior T F) (H : noBridge (startF C.exterior F) (stopF C.exterior F))
    (h : Trace C.mixed (T \ U) new J) (hb : B ⊆ F) (hj : J ⊆ F) :
    ∃ g : C.Piece → ℕ, ∀ r : C.Piece → ℕ,
      (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ g i < g j)) →
      (∀ i ∈ U, ∀ j ∉ T, r j < r i) →
      Timed C.mixed F r (T \ U) new J →
      Ranked C.mixed F K (old K) r U B ∧
      ((placed C F H r).Control U B → (placed C F H r).Protected U) := by
  cases hw with
  | @one D q L hsingle hw =>
    obtain ⟨hn,ha⟩ := hsingle
    have ht := L.active hk hp hb _ hn
    have hready : ReadyOne F L (C.mixed q.val) := by
      refine ⟨hn,ht.1,ht.2,?_⟩
      rcases ha with hc|hc|⟨A,hh,_,t,h₁,h₂,ht⟩
      · exact .inl hc
      · exact .inr (.inl hc)
      exact .inr (.inr ⟨t,h₁,h₂,extra_effective _ hh.attached
        (Trace.private_route L hk.sub_compl h hh) hj ht⟩)
    refine ⟨L.height,?_⟩
    intro r hl he hr
    have hd := L.descend hk hl he
    refine ⟨.one L hready hd,?_⟩
    intro hc x hx hx'
    by_cases hn : x = q.val
    · subst x
      exact .inr ((placed C F H r).guarded L hg hx' hk hp hb (hw hx') hr hj hd he
        (fun i hi hne => (hl i hi _ L.center).mpr (L.apex hi hne)))
    exact .inl (((placed C F H r).classify L hc hd).2.1 _ hx hn).le
  | @two D q L ht =>
    obtain ⟨hq,i,hi,hu,hne,ht⟩ := ht
    refine ⟨L.height,?_⟩
    intro r hl he _
    have hd := L.descend hk hl he
    refine ⟨.two L i hq hi hu hne ht hd,?_⟩
    intro hc x hx hx'
    have hn : x ≠ q.val := by
      intro h
      subst x
      rw [C.mixed_plain hx'] at hq
      exact free_even _ _ hq
    exact .inl (((placed C F H r).classify L hc hd).2.1 _ hx hn).le
  | @three x B he ht hf =>
    subst K
    refine ⟨fun _ => 0,fun _ _ _ _ => ⟨.three rfl ht hf
      (spokes_active hk hp _ hf hs.within hb Contraction.loopless),?_⟩⟩
    intro _ y hy hy'
    have hx : Contraction.Plain x := mem_singleton.mp hy ▸ hy'
    rw [C.mixed_plain hx] at ht
    exact (free_even _ _ ht).elim

end Gap.Ear
