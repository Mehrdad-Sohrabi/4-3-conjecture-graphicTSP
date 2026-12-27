import Gap.AdaptiveHotCuts

/-! Two distinct components carrying a degree-two source each.
The ordinary outlet may have three internal neighbours. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x q : V} {C U Y Z S : Finset V}
    {L : Exterior X V D} {d e : D}

namespace Slice

theorem hot_pair (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hpa : p ≠ a) (hb : ConnectedOn G univ 2) (hs : Subcubic G)
    (hc : c ∈ U) (hx : x ∈ Y) (he : L.Effective c) (he' : L.Effective x)
    (h₂ : (neigh G c).card = 2) (h₂' : (neigh G x).card = 2)
    (h₃ : (neigh G a).card = 3)
    (ha : Exit L a d) (hp : Exit L p e) : TwoLaw G L p a d e := by
  have hg := Shore.nonseparable hb hs
  obtain ⟨hu,_,hu'⟩ := h.rev.bounds_hot hpa.symm hb hs ⟨c,hc⟩ h'.rev ⟨x,hx⟩ hd
  obtain ⟨hy,_,hy'⟩ := h'.rev.bounds_hot hpa.symm hb hs ⟨x,hx⟩ h.rev ⟨c,hc⟩ hd.symm
  by_cases h₁ : 2 ≤ (neigh G a ∩ U).card
  · exact h.network hg hs hpa hc h₂ (hu' h₁).1 he ha hp
  by_cases h₄ : 2 ≤ (neigh G a ∩ Y).card
  · exact h'.network hg hs hpa hx h₂' (hy' h₄).1 he' ha hp
  apply h.two_sources h' hd hpa hg hs hc hx he he' h₂ h₂' _ ha hp
  have hlen := card_inter_add_card_sdiff (neigh G a) (U ∪ Y)
  have hdis : Disjoint (neigh G a ∩ U) (neigh G a ∩ Y) :=
    hd.mono inter_subset_right inter_subset_right
  rw [inter_union_distrib_left,card_union_of_disjoint hdis] at hlen
  omega

theorem hot_change (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hpa : p ≠ a) (hs : Subcubic G)
    (hc : c ∈ U) (he : L.Effective c) (h₂ : (neigh G c).card = 2)
    (h₃ : (neigh G a).card = 3)
    (ha : Exit L a d) (hp : Exit L p e)
    (hz : MinimalShore G Z) (hy : Z ⊆ Y)
    (hpair : ∀ i ∈ Z, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hact : ∀ i ∈ Z, i ∈ C → (neigh G i).card = 2 → L.Effective i)
    (hhot : ∃ i ∈ Z, L.Effective i) : TwoLaw G L p a d e := by
  obtain ⟨H,hh,hb,x,hx,hx₂,hex⟩ := hz.localize hs hpair hact hhot
  have hsub := Shore.down hs hh.1
  have hcu : c ∉ Z := fun h => disjoint_left.mp hd hc (hy h)
  have hau : a ∉ Z := fun h => (h'.inside _ (hy h)).2 rfl
  have hu : Slice H p a U := h.keep hh.1 fun i hi _ _ hij =>
    hh.2 _ _ hij (fun ⟨hiz,_⟩ => disjoint_left.mp hd hi (hy hiz))
  have hY := hh.slice hb hz.size h' hy
  exact (hu.hot_pair hY hd hpa hb hsub hc (hy hx) he hex (by rw [hh.neigh_eq hcu,h₂])
    hx₂ (by rw [hh.neigh_eq hau,h₃]) ha hp).mono hh.1

end Slice
end Gap.Source
