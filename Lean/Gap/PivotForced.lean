import Gap.PivotCircle

/-! # Degree-two corners force retention in the pruned tree -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

open Slots

def fixedSites (C : Cover G) (k : C.Piece) :=
  (fiber k).filter (fun v => C.Corner v ∧ (neigh (core C.packing) v).card = 2 ∧ kept C.m v ≠ ∅)

lemma lower_fixed {v : V} (hv : v ∈ C.fixedSites k) :
    ∃ w, C.packing.Adj v w ∧ C.owner v ≠ C.owner w := by
  obtain ⟨_,hc,hd,hu⟩ := (mem_filter.mp hv)
  obtain ⟨w,hw,hne⟩ := (C.designated hc hd).resolve_left hu
  exact ⟨w,.inl (by change w ∈ kept C.m v; simp [hw]),hne⟩

lemma retained_fixed (P : Plan C.packing G) {v : V} (hv : v ∈ C.fixedSites k) :
    P.tree.Kept C.mandatory k := by
  obtain ⟨w,hw,hne⟩ := lower_fixed hv
  have he : C.owner v = k := mem_fiber.mp (mem_filter.mp hv).1
  exact he ▸ C.on_trunk P (collapse C.packing hw hne)

lemma child_fixed (P : Plan C.packing G) (i : C.TrunkV P) {v : V}
    (hv : v ∈ C.fixedSites i.val) (hn : v ≠ P.lower i.val) : (C.trunk P).hasChild i := by
  obtain ⟨w,hw,hne⟩ := lower_fixed hv
  obtain ⟨a,b,ha,hb,h⟩ := C.trunk_keeps P hw hne
  have he : a = i := Subtype.ext (ha.trans (mem_fiber.mp (mem_filter.mp hv).1))
  subst a
  rcases h with h|h
  · exact (hn h.2.1.symm).elim
  exact ⟨b,fun h => hne (ha.symm.trans ((congrArg Subtype.val h.symm).trans hb)),h.1⟩

lemma ring_fixed (hr : C.RingMember k) (hc : C.circlePart k) (h0 : C.allowance k = 0) :
    2 ≤ (C.fixedSites k).card := by
  have hx : ¬C.Exceptional k := fun h => by have := C.exceptional_allowance h;omega
  have hl (i) (hi : i ∈ fiber k) (hh : C.Corner i) : i ∈ C.fixedSites k := by
    refine mem_filter.mpr ⟨hi,hh,hc.1 _ hi,?_⟩
    intro h
    have ha := C.designated_allowance hx
    have hb := card_pos.mpr (show (C.designatedCorners k).Nonempty from
      ⟨i,mem_filter.mpr ⟨hi,hh,h⟩⟩)
    omega
  obtain ⟨v,hv,h⟩ := hr
  obtain ⟨w,hw⟩ := h
  have hw' := mem_neigh.mp hw
  have hmem : w ∈ fiber k := mem_fiber.mpr ((C.ring_together hw'.reachable).symm.trans hv)
  have hd := card_le_card (show ({v,w} : Finset V) ⊆ C.fixedSites k from
    insert_subset (hl v (mem_fiber.mpr hv) ⟨_,hw⟩)
      (singleton_subset_iff.mpr (hl w hmem ⟨_,mem_neigh.mpr hw'.symm⟩)))
  rwa [card_pair hw'.ne] at hd

lemma Reached.many (h : C.Reached P X T) (hne : k ≠ P.tree.root)
    (hu : Contraction.Noncut (Contraction.graph C.packing G) k)
    (hs : 2 ≤ (C.fixedSites k).card) : X.Through k := by
  have h₁ : ¬ C.fixedSites k ⊆ {P.lower k} := by
    intro hh
    have := card_le_card hh
    rw [card_singleton] at this
    omega
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h₁
  let i : C.TrunkV P := ⟨_,retained_fixed P hv⟩
  exact h.useful i (fun he => hne (congrArg Subtype.val he))
    (child_fixed P i hv (mt mem_singleton.mpr hv')) hu

end Gap.Cover
