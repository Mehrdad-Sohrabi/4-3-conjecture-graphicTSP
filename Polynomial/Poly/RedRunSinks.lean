import Poly.RedRunAway

/-! # Two sinks and a different terminal order in a separated interior -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)}

def RedSinks (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  ∃ J ≤ Contraction.inside k, Region J p q ∧ ∃ c, RedCandidate X k p q c ∧
    ((neigh J c).card = 2 ∨ 1 ≤ C.allowance k ∨ ∃ U, RedPatch X k p q U)

def RedSplit (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  ∃ J ≤ Contraction.inside k, ConnectedOn J univ 2 ∧
    ∃ U, Slice J p q U ∧ (∃ c ∈ U, X.Active k c.val ∧ (neigh J c).card = 2) ∧
      ((neigh J q \ U).card = 1 ∨ ∃ Y, Slice J p q Y ∧ Disjoint U Y ∧
        (∃ x ∈ Y, X.Active k x.val ∧ (neigh J x).card = 2) ∧
        (neigh J q \ (U ∪ Y)).card = 1)

def RedWays (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  RedOptions X k p q ∨ RedSinks X k p q ∨ RedSplit X k p q

theorem red_region {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V}
    {p q c : V} (hb : ConnectedOn J univ 2) (hd : Subcubic J)
    (hne : p ≠ q) (hi : Interior J p q) (hc : Inner p q c) : Region J p q := by
  obtain ⟨U,hu,hcu⟩ := Slice.exists_of_inner J hc
  have hg := Shore.nonseparable hb hd
  refine ⟨hne,hd,hi,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := hu.attached hg hne ⟨_,hcu⟩
    exact ⟨x,hu.inside _ (mem_inter.mp hx).2,mem_neigh.mp (mem_inter.mp hx).1⟩
  · obtain ⟨x,hx⟩ := hu.rev.attached hg hne.symm ⟨_,hcu⟩
    exact ⟨x,hu.inside _ (mem_inter.mp hx).2,mem_neigh.mp (mem_inter.mp hx).1⟩
  rintro S ⟨i,hi⟩ hp _
  exact hb S i (mem_univ _) hi p (mem_univ _) hp

theorem red_shield_sinks (hr : C.RingMember k) (hs : 3 ≤ (activeVertices X k).card)
    (hne : p ≠ q) (hz : RedShield X k p q) : RedSinks X k p q := by
  have hn := nonplain_ring k hr
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  obtain ⟨c,hc⟩ := red_candidate hs p q
  exact ⟨_,le_rfl,red_region (X.internal_connected k hn) hd hne hz.2.2.2.1
    (c:=c) ⟨hc.1,hc.2.1⟩,c,hc,.inr (.inr hz.2.2.2.2.1)⟩

theorem red_cold_rate (hr : C.RingMember k) (he : ¬C.Exceptional k) (hf : X.EffectiveCorners k)
    (hs : 3 ≤ (activeVertices X k).card) (hne : p ≠ q) (hh : ¬ RedHot X k p q) :
    RedWays X k p q ∨ ((neigh (Contraction.inside k) p).card = 3 ∧ RedWays X k q p) := by
  unfold RedHot at hh
  push Not at hh
  obtain ⟨S,hp,hq,hs',hi⟩ := hh
  obtain ⟨U,_,hu⟩ := red_shore_rate hr he hf hs' hp hq (fun i h h₁ => (hi i h h₁).elim)
  obtain ⟨c,hc⟩ := red_candidate hs p q
  by_cases ht : CanThin (Contraction.inside k) q
  · exact .inl (.inl ⟨c,hc,.inr (.inl ⟨.inr (.inr ht),.inr ⟨U,hu⟩⟩)⟩)
  by_cases hl : RedFrozen X k p q
  · by_cases hd : RedTwoRich (Contraction.inside k) p q
    · exact .inl (.inl (red_frozen_pair hr he hf hs hl hd))
    have htp : CanThin (Contraction.inside k) p :=
      of_not_not fun h => hd (red_frozen_cubic hr hf hl h ht)
    have dp := X.degree_range k (nonplain_ring k hr) p.val p.property
    rw [← X.vertex_measure k Subset.rfl p] at dp
    rcases dp with dp|dp
    · exact .inl (.inr (.inl (red_shield_sinks hr hs hne
        (red_frozen_thin hr hf hl dp ht hne ⟨U,hu⟩ hd))))
    have hu' : RedPatch X k q p U := ⟨hu.2.1,hu.1,hu.2.2⟩
    exact .inr ⟨dp,.inl ⟨c,⟨hc.2.1,hc.1,hc.2.2⟩,
      .inr (.inl ⟨.inr (.inr htp),.inr ⟨U,hu'⟩⟩)⟩⟩
  unfold RedFrozen at hl
  push Not at hl
  obtain ⟨i,hi,ht⟩ := hl
  exact .inl (.inl ⟨i,hi,.inr (.inl ⟨.inr (.inl ht),.inr ⟨U,hu⟩⟩)⟩)

end Poly.Layout.Physical
