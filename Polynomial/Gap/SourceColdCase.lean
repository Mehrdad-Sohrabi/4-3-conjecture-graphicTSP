import Gap.SourceColdSpot

/-! Two disjoint quiet shores suffice in the last case. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}
variable {Y D : Type} [DecidableEq Y] [Fintype D]
    {L : Exterior Y ↥(fiber k) D} {d e : D}

theorem obstacle_or_quote [Fintype Y] (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q) (dq : (neigh (inside k) q).card = 3)
    (hl : L.Linked p q) (hp : Exit L p e) (hq : Exit L q d)
    (he : ∀ v, Inner p q v → (L.Effective v ↔ X.Active k v.val))
    (hoff : ∃ v, Inner p q v ∧ L.Effective v) :
    Obstacle (inside k) L.Effective p q ∨ Estimate (inside k) L p q d e := by
  rcases X.cold_or_estimate hr hex ha hne dq hl hp hq he hoff with h|⟨S,hps,hqs,hz⟩
  · exact .inr h
  have hs := (show Subcubic C.packing from C.subcubic).part (fiber k)
  by_cases h : Start (inside k) L.Effective S p q
  · exact .inr (Estimate.patch hz hs hps hqs hne hq h e)
  exact .inl (obstacle hs (ring_pair (C:=C) (nonplain_ring k hr))
    (X.export_active ha hne hl he) dq hps hqs hz h)

def LocalPair (k : C.Piece) (p q : ↥(fiber k)) :=
  ∃ Z T, (∀ v ∈ Z, ¬ X.Active k v) ∧ (∀ v ∈ T, ¬ X.Active k v) ∧
    Narrow X.a X.b (fiber k) Z ∧ Narrow X.a X.b (fiber k) T ∧
    Disjoint Z T ∧ p.val ∉ Z ∧ p.val ∉ T ∧ q.val ∉ Z ∧ q.val ∉ T


omit [Fintype D] in
theorem local_pair (hr : C.RingMember k)
    (he : ∀ v, Inner p q v → (L.Effective v ↔ X.Active k v.val))
    (h : Obstacle (inside k) L.Effective p q)
    (ht : ∃ S T, Rich (inside k) S ∧ Rich (inside k) T ∧ Disjoint S T ∧
      p ∉ S ∧ p ∉ T ∧ q ∉ S ∧ q ∉ T) :
    X.LocalPair k p q := by
  obtain ⟨S,T,hs,ht,hdis,hps,hpt,hqs,hqt⟩ := ht
  have hk := nonplain_ring k hr
  obtain ⟨A,ha,hA⟩ := X.shrink_rich hk hs hps
  obtain ⟨B,hb,hB⟩ := X.shrink_rich hk ht hpt
  have hd' : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (ha hv)
    exact disjoint_left.mp hdis hz (by simpa using hb hw)

  have h₀ (Z) (hz : Narrow X.a X.b (fiber k) Z) (hp : p.val ∉ Z) (hq : q.val ∉ Z)
      (v) (hv : v ∈ Z) : ¬ X.Active k v := by
    let i : ↥(fiber k) := ⟨v,hz.sub.1 hv⟩
    have hi : Inner p q i := ⟨fun hh => hp (congrArg Subtype.val hh ▸ hv),
      fun hh => hq (congrArg Subtype.val hh ▸ hv)⟩
    exact fun hc => h.quiet _ (mt Blocks.mem_shore.mp hp) (mt Blocks.mem_shore.mp hq)
      (X.minimal_shore hz) i (Blocks.mem_shore.mpr hv) ((he i hi).mpr hc)
  have h₁ : p.val ∉ A := fun h => hps (by simpa using ha h)
  have h₂ : p.val ∉ B := fun h => hpt (by simpa using hb h)
  have h₃ : q.val ∉ A := fun h => hqs (by simpa using ha h)
  have h₄ : q.val ∉ B := fun h => hqt (by simpa using hb h)
  exact ⟨A,B,h₀ _ hA h₁ h₃,h₀ _ hB h₂ h₄,hA,hB,hd',h₁,h₂,h₃,h₄⟩

end Gap.Ear.Wiring
