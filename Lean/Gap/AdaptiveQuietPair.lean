import Gap.AdaptiveCubic

/-! A quiet, linked pair of outlets can have either degree at either end. -/
noncomputable section

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

theorem quiet_pair (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hd : X.Down k)
    (ho : (X.outs k).card = 2) (hs : X.Separate k) (hl : X.LinkedExits k)
    (hq : ∀ v ∈ fiber k, (∀ e ∈ X.outs k, X.a e ≠ v) → ¬ X.Active k v) :
    X.Accountable k ∅ (base k) := by
  by_cases ht : X.ThinPair k
  · exact X.thin_ring hr hex hd ha ho hs ht hl
  obtain ⟨i,j,hij,hout⟩ := Finset.card_eq_two.mp ho
  have hi : i ∈ X.outs k := by simp [hout]
  have hj : j ∈ X.outs k := by simp [hout]
  let p : ↥(fiber k) := ⟨X.a i,(mem_filter.mp hi).2.1⟩
  let q : ↥(fiber k) := ⟨X.a j,(mem_filter.mp hj).2.1⟩
  have hne : p ≠ q := fun h => hij (hs hi hj (congrArg Subtype.val h))
  have cubic (v : ↥(fiber k)) (e) (he : e ∈ X.outs k) (hv : X.a e = v.val) :
      (neigh (inside k) v).card = 3 := by
    rw [X.vertex_measure k Subset.rfl]
    apply (X.degree_range k (nonplain_ring k hr) _ v.property).resolve_left
    intro h
    rw [hout,mem_insert,mem_singleton] at he
    have hh (d) (hd : d ∈ X.outs k) : d = i ∨ d = j := by simpa [hout] using hd
    rcases he with rfl|rfl
    · exact ht ⟨_,hj,fun d hd hne => by rw [(hh d hd).resolve_right hne,hv]; exact h.le⟩
    exact ht ⟨_,hi,fun d hd hne => by rw [(hh d hd).resolve_left hne,hv]; exact h.le⟩
  left
  apply X.quiet_cubic hr hex ha hd hout (p:=p) (q:=q) rfl rfl hne
    (hl _ hi _ hj) (cubic _ _ hi rfl) (cubic _ _ hj rfl)
  intro v hv
  apply hq _ v.property
  intro e he h
  rw [hout,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact hv.1 (Subtype.ext h.symm)
  exact hv.2 (Subtype.ext h.symm)

end Gap.Ear.Wiring

