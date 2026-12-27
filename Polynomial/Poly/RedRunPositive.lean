import Poly.RedRunCommon

/-! # Two departures with positive allowance and no fixed sites -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)}

theorem red_any_thin (hs : 3 ≤ (activeVertices X k).card) (hp : 1 ≤ C.allowance k)
    (hi : CanThin (Contraction.inside k) q) : RedOptions X k p q := by
  obtain ⟨c,hc⟩ := red_candidate hs p q
  exact ⟨c,hc,.inr (.inl ⟨.inr (.inr hi),.inl hp⟩)⟩

theorem red_bad_corner (X : Wiring C.packing G) (hr : C.RingMember k)
    (p : ↥(fiber k)) (he : ¬C.Exceptional k)
    (hs : C.allowance k ≤ 1) (hh : C.fixedSites k = ∅) :
    ∃ t : ↥(fiber k), ∀ i ∈ corners C k, i ≠ t → (neigh (Contraction.inside k) i).card = 3 := by
  have h₁ : ∃ t : ↥(fiber k), ∀ i : ↥(fiber k), i.val ∈ C.designatedCorners k → i = t := by
    by_cases h : (C.designatedCorners k).Nonempty
    · obtain ⟨v,hv⟩ := h
      refine ⟨⟨v,(mem_filter.mp hv).1⟩,fun i hi => Subtype.ext ?_⟩
      exact card_le_one.mp ((C.designated_allowance he).trans hs) _ hi _ hv
    exact ⟨p,fun i hi => (h ⟨_,hi⟩).elim⟩
  obtain ⟨t,ht⟩ := h₁
  refine ⟨t,?_⟩
  intro i hi hne
  rw [X.vertex_measure k Subset.rfl i]
  refine (X.degree_range k (nonplain_ring _ hr) _ i.property).resolve_left ?_
  intro h₂
  apply hne
  have hci := (mem_filter.mp hi).2
  refine ht i (mem_filter.mpr ⟨i.property,hci,?_⟩)
  by_contra h
  rw [insideAt,X.inner_card k _ i.property] at h₂
  have h' : i.val ∈ C.fixedSites k := mem_filter.mpr ⟨i.property,hci,h₂,h⟩
  simp [hh] at h'

theorem red_positive_pair (hc : Mandate.Critical C k)
    (hs : 3 ≤ (activeVertices X k).card) (hp : 1 ≤ C.allowance k)
    (hh : C.fixedSites k = ∅) (hne : p ≠ q)
    (ha : X.Active k p.val) (hb : X.Active k q.val) :
    RedOptions X k p q ∨ RedOptions X k q p := by
  by_cases htp : CanThin (Contraction.inside k) p
  · exact .inr (red_any_thin hs hp htp)
  by_cases htq : CanThin (Contraction.inside k) q
  · exact .inl (red_any_thin hs hp htq)
  left
  by_cases hthin : ∃ c, RedCandidate X k p q c ∧ CanThin (Contraction.inside k) c
  · obtain ⟨c,hc,hh⟩ := hthin
    exact ⟨c,hc,.inr (.inl ⟨.inr (.inl hh),.inl hp⟩)⟩
  obtain ⟨c,hc'⟩ := red_candidate hs p q
  refine ⟨c,hc',.inr (.inr (.inl ⟨hp,?_⟩))⟩
  have he := red_no_exception X hc.1 hne htp htq
  obtain ⟨t,ht⟩ := red_bad_corner X hc.1 p he hc.2.2.1 hh
  have hlocked (i : ↥(fiber k)) (_ : i ≠ t) (hi : X.Active k i.val) :
      ¬CanThin (Contraction.inside k) i := by
    by_cases h : i = p
    · exact h.symm ▸ htp
    by_cases h' : i = q
    · exact h'.symm ▸ htq
    exact fun h₁ => hthin ⟨i,⟨h,h',hi⟩,h₁⟩
  by_cases hpt : p = t
  · exact red_patch_away hc.1 he ht hlocked hb (hpt ▸ hne.symm) (.inr ha) (.inr hb)
  exact red_patch_away hc.1 he ht hlocked ha hpt (.inr ha) (.inr hb)

end Poly.Layout.Physical
