import Poly.RedRunPatches

/-! # One departure site, including zero exits and the root -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)}

theorem red_common_options (hm : Normal X r) (ha : Mandate.Remaining X r k)
    (ho : ¬C.Ordinary k) (hs : 3 ≤ (activeVertices X k).card) (p : ↥(fiber k))
    (he : ∀ i ∈ X.outs k, X.a i = p.val) : RedOptions X k p p := by
  have hr := (ring_shape ha ho).1.1
  have hn := nonplain_ring k hr
  have hb := X.internal_connected k hn
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  by_cases hthin : ∃ c, RedCandidate X k p p c ∧ CanThin (Contraction.inside k) c
  · obtain ⟨c,hc,hh⟩ := hthin
    refine ⟨c,hc,.inl ?_⟩
    rw [ite_eq_left rfl]
    exact hh.graph hb hd
  obtain ⟨c,hc⟩ := red_candidate hs p p
  refine ⟨c,hc,.inr (.inl ⟨.inl rfl,?_⟩)⟩
  by_cases h₀ : C.allowance k = 0
  · have hx : ¬C.Exceptional k := fun h => by have := C.exceptional_allowance h;omega
    have ha' (i : ↥(fiber k)) (hi : i ≠ p) (hact : X.Active k i.val) :
        ¬CanThin (Contraction.inside k) i := fun h => hthin ⟨i,⟨hi,hi,hact⟩,h⟩
    refine .inr (red_patch_away hr hx ?_ ha' hc.2.2 hc.1 (.inl rfl) (.inl rfl))
    intro i hi hne
    rw [X.vertex_measure k Subset.rfl i]
    refine (X.degree_range k hn _ i.property).resolve_left ?_
    intro h₂
    have hp : i.val ∉ (X.outs k).image X.a := by
      intro h
      obtain ⟨j,hj,hj'⟩ := mem_image.mp h
      exact hne (Subtype.ext (hj'.symm.trans (he _ hj)))
    apply ha' i hne ((hm.2.2.1.off h₀ _ i.property (mem_filter.mp hi).2 h₂).resolve_left hp)
    exact .inl ((X.vertex_measure k Subset.rfl i).trans h₂)
  exact .inl (by omega)

theorem red_no_exception (X : Wiring C.packing G) (hr : C.RingMember k)
    (hne : c ≠ q) (hc : ¬CanThin (Contraction.inside k) c)
    (hq : ¬CanThin (Contraction.inside k) q) : ¬C.Exceptional k := by
  intro hx
  have hsize : Fintype.card ↥(fiber k) = 4 := by
    rw [Fintype.card_coe]
    exact (quartet (C.exceptional_cycle hx).1).1
  obtain ⟨dc,ec⟩ := red_not_thin X hr hc
  obtain ⟨dq,eq⟩ := red_not_thin X hr hq
  exact unlocked_four (X.internal_connected k (nonplain_ring k hr)) hsize hne ⟨dc,dq,ec,eq⟩

end Poly.Layout.Physical
