import Gap.AccountsSturdy

/-! # The two ends of a selected cut must both be cubic in the original piece -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {Z U T : Finset V}


omit [Fintype V] [DecidableEq E] in
theorem sturdy_of_member (h : Separation.Nonseparable (induced a b S)) (hh : 3 ≤ S.card) :
    Sturdy a b S := by
  intro U hu hne
  let L := induced a b S
  let R := univ.filter fun v : ↥S => v.val ∈ U
  have hr (v : ↥S) : v ∈ R ↔ v.val ∈ U := by simp [R]
  have hc : ∃ e, (L.a e ∈ R ↔ L.b e ∉ R) := by
    by_contra! hf
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,hj,hju⟩ := exists_of_ssubset hu
    have hp := h.connected.preconnected (⟨i,hu.1 hi⟩ : ↥S) ⟨j,hj⟩
    have hh : ∀ v w, (Separation.graph L).Reachable v w → v ∈ R → w ∈ R := by
      intro v w hv hw
      rw [SimpleGraph.reachable_iff_reflTransGen] at hv
      induction hv with
      | refl => exact hw
      | tail _ he ih =>
        obtain ⟨_,e,he⟩ := he
        specialize hf e
        unfold Links.Ends.joins at he
        grind
    exact hju ((hr _).mp (hh _ _ hp ((hr _).mpr hi)))
  obtain ⟨e,he⟩ := hc
  have hb := (Separation.of_two h.loopless h.noCut (by rwa [Fintype.card_coe])).2
  have hf : ∃ d, d ≠ e ∧ (L.a d ∈ R ↔ L.b d ∉ R) := by
    by_cases ha : L.a e ∈ R
    · exact hb R e ha (he.mp ha)
    obtain ⟨d,hd,hf⟩ := hb Rᶜ e (mem_compl.mpr ha)
      (fun hh => ha (he.mpr (mem_compl.mp hh)))
    simp only [mem_compl] at hf
    exact ⟨d,hd,by change ¬ L.a d ∈ R ↔ ¬ ¬ L.b d ∈ R at hf; tauto⟩
  obtain ⟨d,hd,hf⟩ := hf
  have step (f : Internal a b S) (hh : L.a f ∈ R ↔ L.b f ∉ R) :
      f.val ∈ crosses a b S U := by
    rw [hr,hr] at hh
    exact mem_filter.mpr ⟨mem_univ _,f.property.1,f.property.2,hh⟩
  exact (card_pair (show d.val ≠ e.val from fun he => hd (Subtype.ext he))).symm.trans_le
    (card_le_card (insert_subset (step d hf) (singleton_subset_iff.mpr (step e he))))

omit [Fintype V] [DecidableEq E] in
lemma singleton_cross (hl : ∀ e, a e ≠ b e) (S : Finset V) (v : V) :
    crosses a b S {v} = Missing.inner a b S v := by
  ext e
  simp only [crosses,Missing.inner,inc,mem_filter,mem_univ,true_and,mem_singleton]
  specialize hl e
  grind

omit [Fintype V] [DecidableEq E] in
lemma Narrow.degree (h : Narrow a b S Z) (hs : Sturdy a b S) (hl : ∀ e, a e ≠ b e)
    (v : V) (hv : v ∈ Z) : 2 ≤ (Missing.inner a b Z v).card := by
  rw [← singleton_cross hl]
  apply h.sturdy hs _ _ (singleton_nonempty v)
  refine ⟨singleton_subset_iff.mpr hv,?_⟩
  intro hz
  obtain ⟨w,hw,hb⟩ := h.branch
  have he : Z = {w} := by
    rw [mem_singleton.mp (hz hw)]
    exact Subset.antisymm hz (singleton_subset_iff.mpr hv)
  have hc := h.size
  rw [he,singleton_cross hl,hb] at hc
  contradiction

omit [Fintype V] in
lemma Narrow.site (h : Narrow a b S Z) (hs : Sturdy a b S) (hl : ∀ e, a e ≠ b e)
    (hd : ∀ v ∈ S, (Missing.inner a b S v).card ≤ 3)
    {e : E} (he : e ∈ crosses a b S Z) :
    ∃ x : ↥Z, OuterSite a b Z e x.val ∧ (Missing.inner a b Z x.val).card = 2 ∧
      Missing.inner a b S x.val = insert e (Missing.inner a b Z x.val) := by
  obtain ⟨_,ha,hb,hx⟩ := mem_filter.mp he
  have hp : ∃ x : ↥Z, OuterSite a b Z e x.val := by
    by_cases h : a e ∈ Z
    · exact ⟨⟨_,h⟩,.inl ⟨rfl,hx.mp h⟩⟩
    exact ⟨⟨b e,by tauto⟩,.inr ⟨rfl,h⟩⟩
  obtain ⟨x,hx'⟩ := hp
  have hn : e ∉ Missing.inner a b Z x.val := by
    intro he
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp he
    tauto
  have ht : insert e (Missing.inner a b Z x.val) ⊆ Missing.inner a b S x.val := by
    refine insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,ha,hb⟩) ?_
    · unfold OuterSite at hx'; tauto
    intro f hf
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hi,h.sub.1 ha,h.sub.1 hb⟩
  have h₁ := hd _ (h.sub.1 x.property)
  have h₂ := h.degree hs hl _ x.property
  have h₃ := card_le_card ht
  rw [card_insert_of_notMem hn] at h₃
  exact ⟨x,hx',by omega,(eq_of_subset_of_card_le ht (by rw [card_insert_of_notMem hn]; omega)).symm⟩

end
end Gap.Accounts
