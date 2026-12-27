import Gap.RingDelete

/-! # A ring that has no active sites -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}

attribute [local instance 2500] SetLike.instFintype
variable (X : Wiring C.packing G) (k : C.Piece)

open Slots Shore

lemma nonplain_ring (hr : C.RingMember k) : ¬Contraction.Plain k := by
  obtain ⟨v,rfl,hc⟩ := hr
  exact fun h => C.plain_off_ring h hc

include X in
lemma internal_connected (hk : ¬Contraction.Plain k) :
    ConnectedOn (Blocks.part C.packing (fiber k)) univ 2 := by
  have h := sturdy_of_member (X.member k C.subcubic (three k hk)) (three k hk)
  intro S i _ hi j _ hj
  rw [X.cut_measure k (Subset.refl _)]
  have hs : S.image Subtype.val ⊆ fiber k := by
    rintro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact u.property
  exact h _ ⟨hs,fun hh => hj (by simpa using hh j.property)⟩ ⟨_,mem_image_of_mem _ hi⟩

lemma rigid_ring (hr : C.RingMember k) (t : ↥(fiber k))
    (ha : ∀ i ∈ fiber k, C.Corner i → (X.insideAt k i).card = 3)
    (h : Source.RigidAt (Blocks.part C.packing (fiber k)) t) :
    ∃ m, Tour (Blocks.part C.packing (fiber k)) m ∧
      3 * length m ≤ base k - 4 := by
  have hk := nonplain_ring k hr
  obtain ⟨i,hi,hc⟩ := hr
  obtain ⟨a,b,hab,hh⟩ := card_eq_two.mp (C.two_corner hc)
  have h₁ := mem_neigh.mp (show a ∈ neigh C.F i by rw [hh];simp)
  have h₂ := mem_neigh.mp (show b ∈ neigh C.F i by rw [hh];simp)
  let u : ↥(fiber k) := ⟨i,mem_fiber.mpr hi⟩
  let v : ↥(fiber k) := ⟨a,mem_fiber.mpr ((C.ring_together h₁.reachable).symm.trans hi)⟩
  let w : ↥(fiber k) := ⟨b,mem_fiber.mpr ((C.ring_together h₂.reachable).symm.trans hi)⟩
  have eq (y : ↥(fiber k)) (hc : C.Corner y.val) :
      (neigh (Blocks.part C.packing (fiber k)) y).card = 3 :=
    (X.vertex_measure k (Subset.refl _) y).trans (ha _ y.property hc)
  have he : (Blocks.part C.packing (fiber k)).Adj u v := (C.red h₁).1
  obtain ⟨m,hm,hl⟩ := h.tour (X.internal_connected k hk)
    (Subcubic.part (show Subcubic C.packing from C.subcubic) _) he (eq u hc)
    (eq v ⟨i,mem_neigh.mpr h₁.symm⟩)
    ⟨w,fun e => h₂.ne.symm (congrArg Subtype.val e),fun e => hab.symm (congrArg Subtype.val e),
      eq w ⟨i,mem_neigh.mpr h₂.symm⟩⟩
  rw [Fintype.card_coe] at hl
  exact ⟨m,hm,by unfold base;linarith⟩

end Gap.Ear.Wiring

