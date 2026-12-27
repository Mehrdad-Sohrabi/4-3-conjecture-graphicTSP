import Gap.EarPhysical

/-! # Structural checks on a physical member of the chosen ear system -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Missing Contraction Slots
open scoped Classical
variable {V : Type} [Fintype V] {M G : SimpleGraph V}
  (X : Wiring M G) (k : Member M)

lemma interior {e : X.Wire} (ha : X.a e ∈ fiber k) (hb : X.b e ∈ fiber k) :
    (Contraction.core M).Adj (X.a e) (X.b e) := by
  cases e with
  | inl e => exact e.property.1
  | inr e => exact (X.unequal e ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)).elim

lemma unique_inner {e d : X.Wire} (ha : X.a e ∈ fiber k) (hb : X.b e ∈ fiber k)
    (ha' : X.a d ∈ fiber k) (hb' : X.b d ∈ fiber k)
    (h : (X.a e = X.a d ∧ X.b e = X.b d) ∨ (X.a e = X.b d ∧ X.b e = X.a d)) : e = d := by
  cases e with
  | inr e => exact (X.unequal e ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)).elim
  | inl e =>
    cases d with
    | inr d => exact (X.unequal d ((mem_fiber.mp ha').trans (mem_fiber.mp hb').symm)).elim
    | inl d =>
      simp only [a,b,Sum.elim_inl] at h
      rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext h₁ h₂))
      have hh := e.property.2
      rw [h₁,h₂] at hh
      exact (not_lt_of_ge d.property.2.le hh).elim

variable [DecidableEq V]

lemma inner_card (v : V) (hv : v ∈ fiber k) :
    (inner X.a X.b (fiber k) v).card = (neigh (Contraction.core M) v).card := by
  let f (e : X.Wire) := if X.a e = v then X.b e else X.a e
  have endpoints (e) (he : e ∈ inner X.a X.b (fiber k) v) :
      (X.a e = v ∧ X.b e = f e) ∨ (X.a e = f e ∧ X.b e = v) := by
    have hi := (mem_filter.mp (mem_filter.mp he).1).2
    unfold f
    split <;> tauto
  apply card_bij (fun e _ => f e)
  · intro e he
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    have ho := X.interior k ha hb
    apply mem_neigh.mpr
    rcases endpoints e he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [h₁,h₂] at ho
    · rw [h₁,h₂] at ho
      exact ho.symm
  · intro e he d hd heq
    apply X.unique_inner k (mem_filter.mp he).2.1 (mem_filter.mp he).2.2 (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
    have h₁ := endpoints e he
    have h₂ := endpoints d hd
    grind
  · intro w hw
    have hw' := mem_neigh.mp hw
    have hm := mem_fiber.mpr ((internal.mp hw').2.symm.trans (mem_fiber.mp hv))
    obtain ⟨e,he⟩ := X.kept hw'
    change (X.a e = v ∧ X.b e = w) ∨ (X.a e = w ∧ X.b e = v) at he
    have hne := hw'.ne
    refine ⟨e,?_,?_⟩
    · simp only [Missing.inner,inc,mem_filter,mem_univ,true_and]
      grind
    · unfold f
      split <;> grind

lemma member (hs : Subcubic M) (hn : 3 ≤ (fiber k).card) :
    Separation.Nonseparable (induced X.a X.b (fiber k)) := by
  let D := induced X.a X.b (fiber k)
  have h : Separation.graph D = inside k := by
    ext i j
    rw [inside_edge]
    constructor
    · rintro ⟨_,e,he⟩
      have hu := X.interior k e.property.1 e.property.2
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hu
      · exact hu.symm
    intro he
    refine ⟨fun hij => he.ne (congrArg Subtype.val hij),?_⟩
    obtain ⟨e,⟨ha,hb⟩|⟨ha,hb⟩⟩ := X.kept he
    · simp only at ha hb; exact ⟨⟨e,ha.symm ▸ i.property,hb.symm ▸ j.property⟩,.inl ⟨Subtype.ext ha,Subtype.ext hb⟩⟩
    · simp only at ha hb; exact ⟨⟨e,ha.symm ▸ j.property,hb.symm ▸ i.property⟩,.inr ⟨Subtype.ext ha,Subtype.ext hb⟩⟩
  have h₂ : TwoConnected (Separation.graph D) := h.symm ▸ member_twoConnected hs k
  refine ⟨fun e he => (X.physical e.val).ne (congrArg Subtype.val he),
    h₂.connected ?_,h₂⟩
  rw [Fintype.card_coe]
  exact hn

lemma one {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    (hk : C.Ordinary k) (v : V) (hv : v ∈ fiber k) :
    (X.insideAt k v).card = 2 := by
  have hn : ¬ C.Corner v := fun h => C.cycle_avoids_ring hk.1 hv ⟨v,rfl,h⟩
  have hs : C.owner v = k := mem_fiber.mp hv
  have h := C.noncorner (i:=v) (hs.symm ▸ not_plain hk) hn
  exact (X.inner_card k v hv).trans (by rw [h.2,h.1])

omit [DecidableEq V] in
lemma level_eq {x y : V} (hx : x ∈ fiber k) (hy : y ∈ fiber k) : X.level x = X.level y :=
  congrArg X.rank ((mem_fiber.mp hx).trans (mem_fiber.mp hy).symm)

lemma outgoing_iff {e : ↥X.labels} : Sum.inr e ∈ X.outs k ↔ part M (X.start e) = k := by
  change Sum.inr e ∈ outgoing X.a X.b (fiber k) ↔ _
  simp only [outgoing,mem_filter,mem_univ,true_and,a,b,Sum.elim_inr,mem_fiber]
  exact ⟨And.left,fun he => ⟨he,fun hh => X.unequal e (he.trans hh.symm)⟩⟩

lemma outgoing_label {e : X.Wire} (he : e ∈ X.outs k) :
    ∃ d : ↥X.labels, e = .inr d ∧ part M (X.start d) = k := by
  cases e with
  | inr d => exact ⟨d,rfl,(X.outgoing_iff _).mp he⟩
  | inl d =>
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    exact (hb (mem_fiber.mpr ((internal.mp d.property.1).2.symm.trans (mem_fiber.mp ha)))).elim

end Gap.Ear.Wiring
