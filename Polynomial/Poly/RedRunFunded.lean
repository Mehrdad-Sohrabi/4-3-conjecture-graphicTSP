import Poly.RedRunProtected

/-! # The positive-allowance cases are exhausted by ordinary and two-sink orders -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)}

theorem red_funded_protected (hc : Mandate.Critical C k) (hp : 1 ≤ C.allowance k)
    (hs : 3 ≤ (activeVertices X k).card) (hne : p ≠ q)
    (hpc : p.val ∈ C.fixedSites k) : RedWays X k p q := by
  have hr := hc.1
  have hn := nonplain_ring k hr
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hb := X.internal_connected k hn
  obtain ⟨c,hc'⟩ := red_candidate hs p q
  have hii : Inner p q c := ⟨hc'.1,hc'.2.1⟩
  by_cases hi : Interior (Contraction.inside k) p q
  · exact .inr (.inl ⟨_,le_rfl,red_region hb hd hne hi hii,c,hc',.inr (.inl hp)⟩)
  left
  by_cases hq : CanThin (Contraction.inside k) q
  · exact red_any_thin hs hp hq
  by_cases hthin : ∃ i, RedCandidate X k p q i ∧ CanThin (Contraction.inside k) i
  · obtain ⟨i,hc,hh⟩ := hthin
    exact ⟨i,hc,.inr (.inl ⟨.inr (.inl hh),.inl hp⟩)⟩
  have hd' := red_no_exception X hr hc'.2.1 (fun h => hthin ⟨c,hc',h⟩) hq
  have h₁ : ∃ t : ↥(fiber k), ∀ i : ↥(fiber k), i.val ∈ C.designatedCorners k → i = t := by
    by_cases h : (C.designatedCorners k).Nonempty
    · obtain ⟨v,hv⟩ := h
      refine ⟨⟨v,(mem_filter.mp hv).1⟩,fun i hi => Subtype.ext ?_⟩
      exact card_le_one.mp ((C.designated_allowance hd').trans hc.2.2.1) _ hi _ hv
    exact ⟨p,fun i hi => (h ⟨_,hi⟩).elim⟩
  obtain ⟨t,ht⟩ := h₁
  have corner (i) (hi : i ∈ corners C k) (hip : i ≠ p) (hit : i ≠ t) :
      (neigh (Contraction.inside k) i).card = 3 := by
    rw [X.vertex_measure k Subset.rfl i]
    refine (X.degree_range k hn _ i.property).resolve_left ?_
    intro h₂
    apply hit
    have hci := (mem_filter.mp hi).2
    refine ht i (mem_filter.mpr ⟨i.property,hci,?_⟩)
    by_contra h
    rw [insideAt,X.inner_card k _ i.property] at h₂
    have h' : i.val ∈ C.fixedSites k := mem_filter.mpr ⟨i.property,hci,h₂,h⟩
    exact hip (Subtype.ext (card_le_one.mp (hc.2.2.2 hp) _ h' _ hpc))
  have dp := (X.vertex_measure k Subset.rfl p).trans (Mandate.fixed_degree X hpc)
  obtain ⟨S,hS,hps,hqs,hts⟩ := red_away_bad X hr corner hne dp hq hii hi
  obtain ⟨U,_,hu⟩ := red_patch_outside (X:=X) hr hd' hS hps hqs
    (fun i h hci => corner i hci (ne_of_mem_of_not_mem h hps) (ne_of_mem_of_not_mem h hts))
    (fun i h hact hi => hthin ⟨i,⟨ne_of_mem_of_not_mem h hps,ne_of_mem_of_not_mem h hqs,hact⟩,hi⟩)
  exact ⟨c,hc',.inr (.inr (.inl ⟨hp,U,hu⟩))⟩

end Poly.Layout.Physical
