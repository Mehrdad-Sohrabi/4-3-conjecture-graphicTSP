import Poly.CriticalRunTriangle

namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)}

open Gap.Adaptive

/-- A blocked pair at a terminal root forces a red ring of length at least
five through each active site, in addition to another disjoint red ring. -/
theorem blocked_root_orbit (hm : Normal X r) (ha : Mandate.Remaining X r r)
    (hs : (activeVertices X r).card = 2) (hn : ¬ RingOffer X r r)
    (i : ↥(fiber r)) (hi : X.Active r i.val) :
    5 ≤ (orbit (Member.red C r) i).card ∧ 8 ≤ (corners C r).card := by
  obtain ⟨hh,ha'⟩ := root_shape hm ha
  have hei := ha' i.val (mem_filter.mpr ⟨i.property,hi⟩)
  obtain ⟨_,h₀,hc,_⟩ := ha.resolve_right (by rintro (h|h) <;> exact h.1 rfl)
  have hz := h₀.2.1
  have hx : ¬ C.Exceptional r := fun h => by have := C.exceptional_allowance h; omega
  obtain ⟨a,b,hp⟩ := two_active_vertices hs
  have htw : TwinBarrier (C:=C) r a b := by
    by_contra ht
    exact hn ⟨a,b,hp,ring_run_supply hc.1 hx (hm.2.2.1.closed hz hm.1) hp ht,.inl rfl⟩
  have hno : ¬ Removable (Contraction.inside r) i := by
    by_cases he : i = a
    · subst i
      exact htw.2.2.1
    by_cases he' : i = b
    · subst i
      exact htw.2.2.2.1
    exact (hp.2.2.2 i.val i.property (Subtype.val_injective.ne he)
      (Subtype.val_injective.ne he') hi).elim
  have hu := hh.2.2.2.1
  let F := Member.red C r
  have h₅ : 5 ≤ (orbit F i).card := by
    have hn' : ¬ (orbit F i).card ≤ 3 := fun h => hno (triangle_corner hc.1 hu hei h)
    obtain ⟨m,he⟩ : Odd (orbit F i).card := Member.odd i hei
    omega
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ corners C r, ¬ F.Reachable i j := by
    by_contra! h
    obtain ⟨u,hu',v,hv,huv⟩ := hh.2.2.2.2.2.2
    exact huv (Member.reach.mp ((h _ hu').symm.trans (h _ hv)))
  have h₃ := odd_ring_lower j (mem_filter.mp hj).2
  have hd : Disjoint (orbit F i) (orbit F j) :=
    disjoint_left.mpr fun x hx hy => hij ((orbit_mem.mp hx).trans (orbit_mem.mp hy).symm)
  have hsub : orbit F i ∪ orbit F j ⊆ corners C r :=
    union_subset (odd_ring_lower i hei).2 h₃.2
  have ht := card_le_card hsub
  rw [card_union_of_disjoint hd] at ht
  exact ⟨h₅,le_trans (Nat.add_le_add h₅ h₃.1) ht⟩

def ShortRings (C : Cover G) (r : C.Piece) :=
  (corners C r).card ≤ 7 ∨
    ∀ i ∈ corners C r, (orbit (Member.red C r) i).card ≤ 3

theorem short_root_offer (hm : Normal X r) (ha : Mandate.Remaining X r r)
    (hs : (activeVertices X r).card = 2) (hc : ShortRings C r) : RingOffer X r r := by
  by_contra hn
  obtain ⟨a,b,hp⟩ := two_active_vertices hs
  have ht := blocked_root_orbit hm ha hs hn a hp.2.1
  rcases hc with hc|hc
  · exact absurd hc (by omega)
  have hh := hc a (mem_filter.mpr ⟨mem_univ _, (root_shape hm ha).2 _
    (mem_filter.mpr ⟨a.property,hp.2.1⟩)⟩)
  omega

end Poly.Layout.Physical
