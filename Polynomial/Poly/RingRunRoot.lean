import Poly.RingRunBranches

/-! # Size and parity of a residual root

All red corners of a residual root are cubic in its internal graph.
The handshake lemma forces an even number of corners.  An individual
red ring has odd order, so at least two disjoint rings are present.
-/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open Gap.Adaptive
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)}

theorem odd_ring_lower (i : ↥(fiber k)) (hi : C.Corner i.val) :
    3 ≤ (orbit (Adaptive.Member.red C k) i).card ∧
      orbit (Adaptive.Member.red C k) i ⊆ corners C k := by
  let F := Adaptive.Member.red C k
  constructor
  · have hs : insert i (neigh F i) ⊆ orbit F i := by
      apply insert_subset (orbit_mem.mpr .rfl)
      exact fun j hj => orbit_mem.mpr (mem_neigh.mp hj).reachable
    have hc := card_le_card hs
    rw [card_insert_of_notMem (by simp), show (neigh F i).card = 2 from
      Adaptive.Member.degree i hi] at hc
    exact hc
  intro j hj
  rw [orbit_mem,SimpleGraph.reachable_iff_reflTransGen] at hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  cases hj with
  | refl => exact hi
  | @tail w _ _ he => exact ⟨_,mem_neigh.mpr (show C.F.Adj _ _ from he.symm)⟩

def CubicCorners (C : Cover G) (k : C.Piece) :=
  ∀ i : ↥(fiber k), C.Corner i.val → (neigh (Contraction.inside k) i).card = 3

theorem corners_even (hr : C.RingMember k) (h : CubicCorners C k) :
    Even (corners C k).card := by
  let H := Contraction.inside k
  have eq : corners C k = univ.filter (fun i => Odd (H.degree i)) := by
    ext i
    have same : H.degree i = (neigh H i).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext j
      simp
    simp only [corners,mem_filter,mem_univ,true_and,same]
    by_cases hh : C.Corner i.val
    · have he : (neigh H i).card = 3 := h i hh
      exact iff_of_true hh (by rw [he];decide)
    have hp := nonplain_ring k hr
    have h₀ := C.noncorner (i:=i.val)
      (by change ¬Contraction.Plain (Contraction.part C.packing i.val)
          rw [mem_fiber.mp i.property]; exact hp) hh
    have he : (neigh H i).card = 2 := by
      unfold H
      rw [member_degree,h₀.2,h₀.1]
    exact iff_of_false hh (by rw [he];decide)
  rw [eq]
  exact H.even_card_odd_degree_vertices

theorem two_disjoint_rings (hr : C.RingMember k) (h : CubicCorners C k) :
    (∃ i ∈ corners C k, ∃ j ∈ corners C k, ¬ C.F.Reachable i.val j.val) ∧
    6 ≤ (corners C k).card := by
  obtain ⟨v,hv,hc⟩ := hr
  let i : ↥(fiber k) := ⟨v,mem_fiber.mpr hv⟩
  let F := Adaptive.Member.red C k
  have hh : C.Corner i.val := hc
  have hi := odd_ring_lower i hh
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ corners C k, ¬ F.Reachable i j := by
    by_contra! hn
    have he : orbit F i = corners C k :=
      Subset.antisymm hi.2 (fun j hj => orbit_mem.mpr (hn _ hj))
    have ho : Odd (orbit F i).card := Adaptive.Member.odd i hh
    rw [he] at ho
    exact Nat.not_odd_iff_even.mpr (corners_even ⟨v,hv,hc⟩ h) ho
  refine ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩,j,hj,fun e =>
    hij (Adaptive.Member.reach.mpr e)⟩,?_⟩
  have hj' := odd_ring_lower j (mem_filter.mp hj).2
  have hd : Disjoint (orbit F i) (orbit F j) :=
    disjoint_left.mpr fun x hx hy => hij ((orbit_mem.mp hx).trans (orbit_mem.mp hy).symm)
  have hs : orbit F i ∪ orbit F j ⊆ corners C k := union_subset hi.2 hj'.2
  have ht := card_le_card hs
  rw [card_union_of_disjoint hd] at ht
  exact le_trans (Nat.add_le_add hi.1 hj'.1) ht

end Poly.Layout.Physical
