import Gap.AccountsRim

/-! # The strict price in both the cyclic and the branching case -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Slots Shore
variable {Z : Finset V}

attribute [local instance 2500] SetLike.instFintype

lemma narrow_strict (hm : Narrow (a H.links) (b H.links) (fiber k) Z)
    (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (x y : ↥Z) (hne : x ≠ y)
    (hx : (Missing.inner (a H.links) (b H.links) Z x.val).card = 2)
    (hy : (Missing.inner (a H.links) (b H.links) Z y.val).card = 2)
    (heq : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val →
      Missing.inner (a H.links) (b H.links) Z v = H.inn k v)
    (h₃ : ∀ v ∈ Z, C.Corner v → (H.inn k v).card ≠ 2) :
    StrictPair G Z x y := by
  apply strict_in_host (C:=C)
  have h := H.narrow_piece k hm x y hne hx hy heq
  by_cases hh : ∃ i, (neigh (Blocks.part C.packing Z) i).card = 3
  · exact h.strict hh
  push Not at hh
  have hk : ¬Contraction.Plain k :=
    fun h => hne (Subtype.ext (h _ _ (mem_fiber.mp (hm.sub.1 x.property))
      (mem_fiber.mp (hm.sub.1 y.property))))
  have hd (z : ↥Z) : (neigh (Blocks.part C.packing Z) z).card = 2 := by
    have h₁ := h.subcubic z
    change (neigh (Blocks.part C.packing Z) z).card ≤ 3 at h₁
    have h₂ := hm.degree (sturdy_of_member (H.member k hk) (three k hk))
      (fun e => (Plan.host H.links C.packing_host e).ne) _ z.property
    rw [← H.vertex_measure k hm.sub.1 z] at h₂
    have := hh z
    omega
  have hn (z : ↥Z) (h₁ : z ≠ x) (h₂ : z ≠ y) : ¬C.Corner z.val := by
    intro hc
    apply h₃ _ z.property hc
    rw [← heq _ z.property (fun he => h₁ (Subtype.ext he)) (fun he => h₂ (Subtype.ext he))]
    exact (H.vertex_measure k hm.sub.1 z).symm.trans (hd z)
  have ha : (Blocks.part C.packing Z).Adj x y := by
    obtain ⟨v,hv,hhv⟩ := hm.branch
    let z : ↥Z := ⟨v,hv⟩
    have h₄ : (H.inn k z.val).card = 3 := hhv
    by_cases h₁ : z = x
    · rw [h₁] at h₄
      exact H.adjacent_in_cycle k hm.sub.1 x y h₄ (hd x) hn
    by_cases h₂ : z = y
    · rw [h₂] at h₄
      exact (H.adjacent_in_cycle k hm.sub.1 y x h₄ (hd y) (fun w hw hv => hn w hv hw)).symm
    rw [← heq _ z.property (fun he => h₁ (Subtype.ext he)) (fun he => h₂ (Subtype.ext he)),
      ← H.vertex_measure k hm.sub.1 z,hd z] at h₄
    contradiction
  exact h.cycle hd ha (long_cycle k hm.sub.1 hr hex x y hne ha hd hn)

end
end Gap.Cover.Augmentation
