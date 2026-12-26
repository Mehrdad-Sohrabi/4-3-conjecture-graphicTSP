import Gap.AccountsPiece

/-! # A leaf shore that is a cycle has adjacent terminals unless it supplies a source -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Slots Shore
variable {Z : Finset V}

attribute [local instance 2500] SetLike.instFintype

lemma adjacent_in_cycle (hz : Z ⊆ fiber k) (x y : ↥Z)
    (h₁ : (H.inn k x.val).card = 3)
    (h₂ : (neigh (Blocks.part C.packing Z) x).card = 2)
    (h₃ : ∀ z : ↥Z, z ≠ x → z ≠ y → ¬C.Corner z.val) :
    (Blocks.part C.packing Z).Adj x y := by
  have hv := hz x.property
  have hc : C.Corner x.val := by
    by_contra h
    have hx := card_le_card (show neigh (core C.packing) x.val ⊆ neigh C.packing x.val from
      fun _ he => mem_neigh.mpr (mem_neigh.mp he).1)
    have hd := C.units_small x.val
    rw [C.neighbors] at hd
    rw [C.packing_degree,not_nonempty_iff_eq_empty.mp h,card_empty] at hx
    rw [H.inner_card k x.val hv] at h₁
    omega
  by_contra he
  have hu : (neigh (Blocks.part C.packing Z) x).image Subtype.val ⊆ kept C.m x.val := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    have hj := mem_neigh.mp hz
    exact Or.resolve_right (show C.packing.Adj x.val z.val from hj)
      (fun hr => h₃ z hj.ne.symm (fun h => he (h ▸ hj)) ⟨_,mem_neigh.mpr hr.symm⟩)
  have hh := (card_le_card hu).trans (C.full.kept_le x.val)
  rw [C.cap_corner hc,card_image_of_injective _ Subtype.val_injective,h₂] at hh
  omega

lemma long_cycle (hz : Z ⊆ fiber k) (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (x y : ↥Z) (_hne : x ≠ y) (ha : (Blocks.part C.packing Z).Adj x y)
    (hc : ∀ z, (neigh (Blocks.part C.packing Z) z).card = 2)
    (h₃ : ∀ z : ↥Z, z ≠ x → z ≠ y → ¬C.Corner z.val) : 4 ≤ Fintype.card ↥Z := by
  by_contra! h
  let F := Blocks.part C.packing Z
  obtain ⟨z,hz'⟩ := exists_mem_notMem_of_card_lt_card (s:={y}) (t:=neigh F x)
    (by rw [card_singleton,hc]; decide)
  have hxz := mem_neigh.mp hz'.1
  have hzy : z ≠ y := mt mem_singleton.mpr hz'.2
  have hyz : F.Adj y z := by
    by_contra hh
    have hs : insert y (insert z (neigh F y)) ⊆ (univ : Finset ↥Z) := subset_univ _
    have ht := card_le_card hs
    rw [card_univ,card_insert_of_notMem (by simp [hzy.symm]),card_insert_of_notMem
      (mt mem_neigh.mp hh),hc] at ht
    omega
  have hv : C.owner z.val = k := mem_fiber.mp (hz z.property)
  exact h₃ z hxz.ne.symm hzy (C.triangle_corner (by rw [hv];exact hr) (by rw [hv];exact hex)
    hxz.symm ha hyz)

end
end Gap.Cover.Augmentation
