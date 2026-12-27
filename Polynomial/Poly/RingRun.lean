import Poly.MarkOutcomes

/-! # No unpaid circular ring, even in the presence of incoming wires

Every corner has two distinct neighbours in its red ring.  All three
vertices are corners of the same member.  On a circular member of zero
allowance they are all fixed.  This excludes the residual obstruction
with precisely two fixed sites, regardless of the wiring.
-/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k : C.Piece} {S : Finset (Fin n)}

theorem ring_corner_count (hr : C.RingMember k)
    (h : ∀ i ∈ fiber k, C.Corner i → i ∈ S) : 3 ≤ S.card := by
  obtain ⟨i,hi,hc⟩ := hr
  have hs : insert i (neigh C.F i) ⊆ S := by
    apply insert_subset (h i (mem_fiber.mpr hi) hc)
    intro j hj
    have he := mem_neigh.mp hj
    exact h j (mem_fiber.mpr ((C.ring_together he.reachable).symm.trans hi))
      ⟨i,mem_neigh.mpr he.symm⟩
  have hh := card_le_card hs
  rw [card_insert_of_notMem (by simp), C.two_corner hc] at hh
  exact hh

theorem ring_three_fixed (hr : C.RingMember k) (hc : C.circlePart k)
    (hz : C.allowance k = 0) : 3 ≤ (C.fixedSites k).card := by
  apply ring_corner_count hr
  intro i hi hh
  refine mem_filter.mpr ⟨hi,hh,hc.1 _ hi,?_⟩
  intro he
  have hx : ¬ C.Exceptional k := fun h => by have := C.exceptional_allowance h; omega
  have ha := C.designated_allowance hx
  have hb := card_pos.mpr (show (C.designatedCorners k).Nonempty from
    ⟨i,mem_filter.mpr ⟨hi,hh,he⟩⟩)
  omega

theorem no_hard_circle (hc : Mandate.HardCircle X k) : False := by
  obtain ⟨h,r,⟨z,_⟩,_,e⟩ := hc
  have := ring_three_fixed r h z
  omega

end Poly.Layout.Physical
