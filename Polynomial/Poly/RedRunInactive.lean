import Poly.RedRunThin

/-! # Inactive critical rings have a single departure vertex -/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece}

theorem inactive_common (hm : Normal X r) (hs : activeVertices X k = ∅)
    {i j} (hi : i ∈ X.outs k) (hj : j ∈ X.outs k) : X.a i = X.a j := by
  by_contra hn
  let a : ↥(fiber k) := ⟨_,(mem_filter.mp hi).2.1⟩
  let b : ↥(fiber k) := ⟨_,(mem_filter.mp hj).2.1⟩
  have hne : a ≠ b := fun he => hn (congrArg Subtype.val he)
  have ha : X.Active k a.val := X.linked_active C.subcubic hi hj rfl rfl hne
    (hm.2.2.2.1 k i hi j hj)
  have he : a.val ∈ activeVertices X k := mem_filter.mpr ⟨a.property,ha⟩
  simp [hs] at he

theorem red_inactive_shape (hm : Normal X r) (ha : Mandate.Remaining X r k)
    (ho : ¬ C.Ordinary k) (hs : activeVertices X k = ∅) :
    C.RingMember k ∧ C.allowance k = 0 ∧ (X.outs k).card ≤ 2 ∧
      ((X.outs k).card = 2 → X.Through k ∧ ∃ t ∈ fiber k, X.Together k t) := by
  obtain ⟨hc,hh⟩ := ring_shape ha ho
  have hsep (he : (X.outs k).card = 2) : ¬X.Separate k := by
    obtain ⟨i,j,hne,h⟩ := card_eq_two.mp he
    have hi : i ∈ X.outs k := by simp [h]
    have hj : j ∈ X.outs k := by simp [h]
    exact fun hx => hne (hx hi hj (inactive_common hm hs hi hj))
  refine ⟨hc.1,?_⟩
  rcases hh with ⟨rfl,hh,_⟩|⟨_,hh,ht⟩
  · exact ⟨hh.2.1,by simp [hm.1]⟩
  obtain ⟨hg,hp⟩ := hh.resolve_right (by
    rintro ⟨_,_,e,d,f,he,_,_,hne,_⟩
    exact hne (inactive_common hm hs (by simp [he]) (by simp [he])))
  refine ⟨?_,hg.2.2.1,?_⟩
  · rcases ht with h|h|⟨_,e,d,f,he,_,_,hne,_⟩
    · exact h.2.1
    · exact (hsep h.2.1.1 h.2.1.2.1).elim
    exact (hne (inactive_common hm hs (by simp [he]) (by simp [he]))).elim
  intro he
  obtain ⟨e,hi⟩ := card_pos.mp hg.2.1
  exact ⟨(hp (nonplain_ring k hc.1) he).resolve_right (hsep he),
    X.a e,(mem_filter.mp hi).2.1,he,fun _ hj => inactive_common hm hs hj hi⟩

theorem red_inactive_supply (hm : Normal X r) (hr : C.RingMember k)
    (hz : C.allowance k = 0) (hs : activeVertices X k = ∅) :
    ∃ a b : ↥(fiber k), (Contraction.inside k).Adj a b ∧
      Unlock.Bud.Supplied (Contraction.inside k) a b := by
  have hx : ¬C.Exceptional k := fun h => by have := C.exceptional_allowance h;omega
  by_cases hh : X.EffectiveCorners k
  · exact red_supplied hr hx hh hs
  unfold EffectiveCorners at hh
  push Not at hh
  obtain ⟨v,hv,hc,hd,hh⟩ := hh
  obtain ⟨e,he,hve⟩ := mem_image.mp ((hm.2.2.1.off hz v hv hc hd).resolve_right hh)
  let a : ↥(fiber k) := ⟨v,hv⟩
  have da : (neigh (Contraction.inside k) a).card = 2 := by
    rw [X.vertex_measure k Subset.rfl a]
    exact hd
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (neigh (Contraction.inside k) a).card by omega)
  have hab := mem_neigh.mp hb
  refine ⟨a,b,hab,X.red_thin_supply hr hx hab.ne da ?_⟩
  intro i hi hia _
  rw [X.vertex_measure k Subset.rfl i]
  refine (X.degree_range _ (nonplain_ring k hr) _ i.property).resolve_left ?_
  intro h₂
  rcases hm.2.2.1.off hz _ i.property hi h₂ with ht|ht
  · obtain ⟨j,hj,hij⟩ := mem_image.mp ht
    exact hia (Subtype.ext (hij.symm.trans ((inactive_common hm hs hj he).trans hve)))
  have he : i.val ∈ activeVertices X k := mem_filter.mpr ⟨i.property,ht⟩
  simp [hs] at he

end Poly.Layout.Physical
