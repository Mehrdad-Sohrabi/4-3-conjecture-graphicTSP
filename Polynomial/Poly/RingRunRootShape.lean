import Poly.RingRunRoot

/-! # A graph-only obstruction to choosing a successful root -/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)}

def IsolatedRing (C : Cover G) (k : C.Piece) :=
  C.allowance k = 0 ∧ C.fixedSites k = ∅ ∧
  (∀ i ∈ fiber k, ∀ j, C.packing.Adj i j → j ∈ fiber k) ∧
  CubicCorners C k ∧ Even (corners C k).card ∧ 6 ≤ (corners C k).card ∧
  (∃ i ∈ corners C k, ∃ j ∈ corners C k, ¬ C.F.Reachable i.val j.val)

theorem root_shape (hm : Normal X r) (ha : Mandate.Remaining X r r) :
    IsolatedRing C r ∧ (∀ v ∈ activeVertices X r, C.Corner v) := by
  rcases ha with ⟨_,hs,hc,hf⟩|⟨hn,_⟩|⟨hn,_⟩
  case inr.inl => exact (hn rfl).elim
  case inr.inr => exact (hn rfl).elim
  have hr := hc.1
  have hp := nonplain_ring r hr
  have hh := hm.2.2.1.closed hs.2.1 hm.1
  have noThin (v) (hv : v ∈ fiber r) (ha : X.Active r v) : (X.insideAt r v).card ≠ 2 :=
    fun hd => hs.2.2 ⟨v,hv,by simp [hm.1],hd,ha⟩
  have hu : CubicCorners C r := by
    intro i hi
    rw [X.vertex_measure r Subset.rfl i]
    exact (X.degree_range _ hp _ i.property).resolve_left
      (fun hd => noThin _ i.property (hh _ i.property hi hd) hd)
  obtain ⟨ht,h₆⟩ := two_disjoint_rings hr hu
  refine ⟨⟨hs.2.1,hf,?_,hu,corners_even hr hu,h₆,ht⟩,?_⟩
  · intro i hi j he
    by_contra hj
    have hi' : C.owner i = r := mem_fiber.mp hi
    have hn : C.owner i ≠ C.owner j := fun h => hj (mem_fiber.mpr (h.symm.trans hi'))
    obtain ⟨h₁,_,h₂⟩ := C.bridge_corner he hn (by rw [hi'];exact hp)
    have hd := hu ⟨i,hi⟩ h₁
    rw [member_degree] at hd
    exact absurd ((congrArg Finset.card h₂).trans (C.two_corner h₁))
      (by change (neigh (core C.packing) i).card ≠ 2; exact ne_of_eq_of_ne hd (by decide))
  intro v hv
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  have hv' : C.owner v = r := mem_fiber.mp hv
  by_contra hn
  have hd := C.noncorner (i:=v) (by rw [hv']; exact hp) hn
  exact noThin _ hv ha (by rw [insideAt,X.inner_card r _ hv,hd.2,hd.1])

end Poly.Layout.Physical
