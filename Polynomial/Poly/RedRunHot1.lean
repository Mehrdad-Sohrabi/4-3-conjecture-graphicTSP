import Poly.RedRunPlan

/-! # One or two separated sources and one ordinary second departure -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Lines
open scoped Classical

namespace RedPlan
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {p c a x y q : V} {C U Y Z S : Finset V} {act : V → Prop}

theorem hot_pair (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hpa : p ≠ a) (hb : ConnectedOn G univ 2) (hs : Subcubic G)
    (hc : c ∈ U) (hx : x ∈ Y) (he : act c) (he' : act x)
    (h₂ : (neigh G c).card = 2) (h₂' : (neigh G x).card = 2)
    (h₃ : (neigh G a).card = 3)
    : Single G act p a := by
  have hg := Shore.nonseparable hb hs
  obtain ⟨hu,_,hu'⟩ := h.rev.bounds_hot hpa.symm hb hs ⟨c,hc⟩ h'.rev ⟨x,hx⟩ hd
  obtain ⟨hy,_,hy'⟩ := h'.rev.bounds_hot hpa.symm hb hs ⟨x,hx⟩ h.rev ⟨c,hc⟩ hd.symm
  by_cases h₁ : 2 ≤ (neigh G a ∩ U).card
  · exact slice_single h hg hc h₂ (hu' h₁).1 he
  by_cases h₄ : 2 ≤ (neigh G a ∩ Y).card
  · exact slice_single h' hg hx h₂' (hy' h₄).1 he'
  refine ⟨_,le_rfl,hb,.inr ⟨U,h,⟨c,hc,he,h₂⟩,
    .inr ⟨Y,h',hd,⟨x,hx,he',h₂'⟩,?_⟩⟩⟩
  have hlen := card_inter_add_card_sdiff (neigh G a) (U ∪ Y)
  have hdis : Disjoint (neigh G a ∩ U) (neigh G a ∩ Y) :=
    hd.mono inter_subset_right inter_subset_right
  rw [inter_union_distrib_left,card_union_of_disjoint hdis] at hlen
  omega

theorem hot_change (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hpa : p ≠ a) (hs : Subcubic G)
    (hc : c ∈ U) (he : act c) (h₂ : (neigh G c).card = 2)
    (h₃ : (neigh G a).card = 3)
   
    (hz : MinimalShore G Z) (hy : Z ⊆ Y)
    (hpair : ∀ i ∈ Z, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hact : ∀ i ∈ Z, i ∈ C → (neigh G i).card = 2 → act i)
    (hhot : ∃ i ∈ Z, act i) : Single G act p a := by
  obtain ⟨H,hh,hb,x,hx,hx₂,hex⟩ := hz.localize hs hpair hact hhot
  have hsub := Shore.down hs hh.1
  have hcu : c ∉ Z := fun h => disjoint_left.mp hd hc (hy h)
  have hau : a ∉ Z := fun h => (h'.inside _ (hy h)).2 rfl
  have hu : Slice H p a U := h.keep hh.1 fun i hi _ _ hij =>
    hh.2 _ _ hij (fun ⟨hiz,_⟩ => disjoint_left.mp hd hi (hy hiz))
  have hY := hh.slice hb hz.size h' hy
  exact (hot_pair hu hY hd hpa hb hsub hc (hy hx) he hex (by rw [hh.neigh_eq hcu,h₂])
    hx₂ (by rw [hh.neigh_eq hau,h₃])).mono hh.1


theorem hot_path (h : Slice G p a U) (hn : ¬ Interior G p a)
    (hpa : p ≠ a) (hb : ConnectedOn G univ 2) (hs : Subcubic G)
    (hc : c ∈ U) (he : act c) (h₂ : (neigh G c).card = 2)
    (h₃ : (neigh G a).card = 3)
   
    (hpair : ∀ i ∉ U, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hact : ∀ i ∉ U, i ∈ C → (neigh G i).card = 2 → act i)
    (hhot : ∀ S, Disjoint U S → p ∉ S → a ∉ S → Adaptive.Rich G S → ∃ i ∈ S, act i)
    (hu : (neigh G p ∩ U).card = 1) (hv : (neigh G a ∩ U).card = 1) :
    Single G act p a := by
  have htp : Shore.d G U = 2 := by rw [h.boundary hpa,hu,hv]
  obtain ⟨i,hi,j,hj,hij,hai,haj⟩ := hpair a (fun h' => (h.inside _ h').2 rfl) h₃
  have ex : ∃ x ∈ C, x ∉ U ∧ G.Adj a x := by
    by_cases hiu : i ∈ U
    · refine ⟨j,hj,?_,haj⟩
      intro hju
      exact hij (card_le_one.mp hv.le _ (mem_inter.mpr ⟨mem_neigh.mpr hai,hiu⟩)
        _ (mem_inter.mpr ⟨mem_neigh.mpr haj,hju⟩))
    exact ⟨i,hi,hiu,hai⟩
  obtain ⟨x,hx,hxu,hax⟩ := ex
  by_cases hxp : x = p
  · subst x
    obtain ⟨Y,hy,hY,hd⟩ := h.other hn
    exact slice_reduce h hc he h₂ h₃ hxu hax
      (h.drop_hot hy hd hpa hb hs ⟨_,hc⟩ hY hax)
  have hxi : Inner p a x := ⟨hxp,hax.ne.symm⟩
  obtain ⟨Y,hy,hxy⟩ := Slice.exists_of_inner G hxi
  have hd := h.separate hy hxy hxu
  by_cases hx₂ : (neigh G x).card = 2
  · exact hot_pair h hy hd hpa hb hs hc hxy he (hact _ hxu hx hx₂) h₂ hx₂ h₃
  have hx₃ : (neigh G x).card = 3 := by
    have hl := hb {x} x (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simp [hxi.1.symm])
    rw [Shore.singleton] at hl
    have hu : (neigh G x).card ≤ 3 := hs x
    omega
  have hyn : p ∉ Y := fun hi => (hy.inside _ hi).1 rfl
  have hya : a ∉ Y := fun hi => (hy.inside _ hi).2 rfl
  by_cases hr : ∃ S ⊆ Y, Adaptive.Rich G S
  · obtain ⟨S,hsy,hrs⟩ := hr
    obtain ⟨Z,hz,hm,hrz⟩ := minimize_rich hb (fun hx => hyn (hsy hx)) hrs
    have hzy := hz.trans hsy
    have hdz := hd.mono_right hzy
    exact hot_change h hy hd hpa hs hc he h₂ h₃ hm hzy
      (fun i hi => hpair i (disjoint_right.mp hdz hi))
      (fun i hi => hact i (disjoint_right.mp hdz hi))
      (hhot Z hdz (fun hh => hyn (hzy hh)) (fun hh => hya (hzy hh)) hrz)
  have haway (S) (hsy : S ⊆ Y) (hxs : x ∈ S) : Shore.d G S ≠ 2 :=
    fun hh => hr ⟨S,hsy,hh,x,hxs,hx₃⟩
  have hty : 3 ≤ Shore.d G Y := by
    have := hb Y x (mem_univ _) hxy p (mem_univ _) hyn
    have := haway Y Subset.rfl hxy
    omega
  have hya := h.two_attachments_hot hy hd hpa hb hs ⟨_,hc⟩ ⟨_,hxy⟩ htp hty h₃
  have hsafe := hy.rev.join_safe h.rev hd.symm hb hs hpa.symm ⟨_,hc⟩ hxy hax hya haway
  exact slice_reduce h hc he h₂ h₃ hxu hax
    (Shore.nonseparable (hsafe.delete hb hax) (Shore.down hs (break_le _ _ _)))

end RedPlan
end Poly.Layout.Physical
