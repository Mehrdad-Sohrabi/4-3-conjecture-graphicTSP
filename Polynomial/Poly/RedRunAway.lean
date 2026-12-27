import Poly.RedRunPositive

/-! # The only remaining inactive-shore case has connected interior -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)}

def RedHot (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  ∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S → Rich (Contraction.inside k) S →
    ∃ i ∈ S, X.Active k i.val

def RedFrozen (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  ∀ i, RedCandidate X k p q i → ¬CanThin (Contraction.inside k) i

def RedTwoRich {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (p q : V) :=
  ∃ S T, Rich H S ∧ Rich H T ∧ Disjoint S T ∧ p ∉ S ∧ p ∉ T ∧ q ∉ S ∧ q ∉ T

def RedShield (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  (neigh (Contraction.inside k) p).card = 2 ∧ ¬CanThin (Contraction.inside k) q ∧
    RedFrozen X k p q ∧ Source.Interior (Contraction.inside k) p q ∧
    (∃ U, RedPatch X k p q U) ∧ ¬RedTwoRich (Contraction.inside k) p q

theorem red_shore_rate (hr : C.RingMember k) (he : ¬C.Exceptional k)
    (hf : X.EffectiveCorners k) (hs : Rich (Contraction.inside k) S)
    (hp : p ∉ S) (hq : q ∉ S)
    (ha : ∀ i ∈ S, X.Active k i.val → ¬CanThin (Contraction.inside k) i) :
    ∃ U ⊆ S, RedPatch X k p q U := by
  refine red_patch_outside hr he hs hp hq ?_ ha
  intro i hi hc
  have hd := X.degree_range k (nonplain_ring k hr) i.val i.property
  rw [← X.vertex_measure k Subset.rfl i] at hd
  exact hd.resolve_left fun h => ha i hi (X.active_corners hf _ (mem_filter.mp hc).2 h) (.inl h)

theorem red_frozen_pair (hr : C.RingMember k) (he : ¬C.Exceptional k)
    (hf : X.EffectiveCorners k) (hs : 3 ≤ (activeVertices X k).card)
    (hl : RedFrozen X k p q) (ht : RedTwoRich (Contraction.inside k) p q) :
    RedOptions X k p q := by
  obtain ⟨S,T,hS,hT,hd,hps,hpt,hqs,hqt⟩ := ht
  obtain ⟨U,hu,hi⟩ := red_shore_rate hr he hf hS hps hqs
    (fun i h h₁ => hl _ ⟨ne_of_mem_of_not_mem h hps,ne_of_mem_of_not_mem h hqs,h₁⟩)
  obtain ⟨W,hw,hj⟩ := red_shore_rate hr he hf hT hpt hqt
    (fun i h h₁ => hl _ ⟨ne_of_mem_of_not_mem h hpt,ne_of_mem_of_not_mem h hqt,h₁⟩)
  obtain ⟨c,hc⟩ := red_candidate hs p q
  exact ⟨c,hc,.inr (.inr (.inr ⟨U,W,(hd.mono_left hu).mono_right hw,hi,hj⟩))⟩

theorem red_frozen_cubic (hr : C.RingMember k) (hf : X.EffectiveCorners k)
    (hl : RedFrozen X k p q) (hp : ¬CanThin (Contraction.inside k) p)
    (hq : ¬CanThin (Contraction.inside k) q) :
    RedTwoRich (Contraction.inside k) p q := by
  have hn := nonplain_ring k hr
  have hc (i : ↥(fiber k)) (hi : C.Corner i.val) :
      (neigh (Contraction.inside k) i).card = 3 := by
    have hd := X.degree_range k hn i.val i.property
    rw [← X.vertex_measure k Subset.rfl i] at hd
    refine hd.resolve_left ?_
    intro h₂
    have hm : i ≠ p := fun h => hp (.inl (h ▸ h₂))
    have hm' : i ≠ q := fun h => hq (.inl (h ▸ h₂))
    exact hl i ⟨hm,hm',X.active_corners hf _ hi h₂⟩ (.inl h₂)
  obtain ⟨dp,ep⟩ := red_not_thin X hr hp
  obtain ⟨dq,eq⟩ := red_not_thin X hr hq
  exact two_rich (X.internal_connected k hn) (quiet_fork hn hc dp) (quiet_fork hn hc dq) ep eq

theorem red_frozen_thin (hr : C.RingMember k) (hf : X.EffectiveCorners k)
    (hl : RedFrozen X k p q) (hp : (neigh (Contraction.inside k) p).card = 2)
    (hq : ¬CanThin (Contraction.inside k) q) (hne : p ≠ q)
    (hh : ∃ U, RedPatch X k p q U) (ht : ¬RedTwoRich (Contraction.inside k) p q) :
    RedShield X k p q := by
  have hn := nonplain_ring k hr
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  obtain ⟨dq,eq⟩ := red_not_thin X hr hq
  refine ⟨hp,hq,hl,?_,hh,ht⟩
  exact Source.unique_interior (act:=fun i => X.Active k i.val) (X.internal_connected k hn)
    hd hne hp dq (ring_pair hn) (fun i hi => X.active_corners hf i (mem_filter.mp hi).2)
    eq (fun i hi ha => red_not_thin X hr (hl i ⟨hi.1,hi.2,ha⟩)) ht

end Poly.Layout.Physical
