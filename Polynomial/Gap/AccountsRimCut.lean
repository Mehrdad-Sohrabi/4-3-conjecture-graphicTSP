import Gap.AccountsRimPrice

/-! # Zero allowance at a ring member with a separated shore -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Slots Shore
variable {Z : Finset V}

attribute [local instance 2500] SetLike.instFintype

theorem ring_cut (hs : H.ThinSites k) (hr : C.RingMember k) (h0 : C.allowance k = 0)
    (hroot : k ≠ H.plan.tree.root) {T : Finset V}
    (ht : T ⊆ fiber k) (hl : H.plan.lower k ∉ T)
    (hb : Branching (a H.links) (b H.links) (fiber k) T)
    (hc : (crosses (a H.links) (b H.links) (fiber k) T).card ≤ 2)
    (ho : ∀ e, a H.links e ∈ T → b H.links e ∈ fiber k)
    (ha : H.SmallContacts k T) :
    H.fitsGate k (H.allowanceCost k 0) := by
  have hex : ¬ C.Exceptional k := fun he => by have := C.exceptional_allowance he;omega
  have hk : ¬Contraction.Plain k := by
    obtain ⟨i,rfl,hcorner⟩ := hr
    exact fun h => C.plain_off_ring h hcorner
  by_cases hh : H.Anchored k
  · have hm := H.payment k hk
    rw [feeCount,ite_eq_left hh,ite_eq_left hs] at hm
    exact (show Can _ _ _ _ _ _ _ from hm).gate
  apply H.price_cut k hs ht hl hb hc ho ha
  intro Z hz hm _ x y hne hx hy heq _
  apply H.narrow_strict k hm hr hex x y hne hx hy heq
  intro v hv hv' hd
  have hmem := H.omitted k hk hh hroot
    (mem_filter.mpr ⟨ht (hz hv),hv',hd⟩ : v ∈ (fiber k).filter (fun v => C.Corner v ∧ (H.inn k v).card = 2))
  rcases mem_union.mp hmem with he|he
  · have h₁ := C.designated_allowance hex
    have h₂ := card_pos.mpr ⟨v,he⟩
    omega
  obtain ⟨e,he₂,rfl⟩ := mem_image.mp he
  exact (mem_filter.mp he₂).2.2 (ho e (hz hv))

end
end Gap.Cover.Augmentation
