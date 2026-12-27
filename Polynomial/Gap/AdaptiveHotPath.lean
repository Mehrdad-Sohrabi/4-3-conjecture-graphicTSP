import Gap.AdaptiveHotSources

/-! A first source separated from both outlets by one contact each.
Every rich two-edge shore outside its component has an effective site. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x q : V} {C U Y Z S : Finset V}
    {L : Exterior X V D} {d e : D}

namespace Slice

theorem hot_path (h : Slice G p a U) (hn : ¬ Interior G p a)
    (hpa : p ≠ a) (hb : ConnectedOn G univ 2) (hs : Subcubic G)
    (hc : c ∈ U) (he : L.Effective c) (h₂ : (neigh G c).card = 2)
    (h₃ : (neigh G a).card = 3)
    (ha : Exit L a d) (hp : Exit L p e)
    (hpair : ∀ i ∉ U, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hact : ∀ i ∉ U, i ∈ C → (neigh G i).card = 2 → L.Effective i)
    (hhot : ∀ S, Disjoint U S → p ∉ S → a ∉ S → Adaptive.Rich G S → ∃ i ∈ S, L.Effective i)
    (hu : (neigh G p ∩ U).card = 1) (hv : (neigh G a ∩ U).card = 1) :
    TwoLaw G L p a d e := by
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
    exact h.reduce_hot hpa hs hc he h₂ ha hp h₃ hxu hax
      (h.drop_hot hy hd hpa hb hs ⟨_,hc⟩ hY hax)
  have hxi : Inner p a x := ⟨hxp,hax.ne.symm⟩
  obtain ⟨Y,hy,hxy⟩ := Slice.exists_of_inner G hxi
  have hd := h.separate hy hxy hxu
  by_cases hx₂ : (neigh G x).card = 2
  · exact h.hot_pair hy hd hpa hb hs hc hxy he (hact _ hxu hx hx₂) h₂ hx₂ h₃ ha hp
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
    exact h.hot_change hy hd hpa hs hc he h₂ h₃ ha hp hm hzy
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
  exact h.reduce_hot hpa hs hc he h₂ ha hp h₃ hxu hax
    (Shore.nonseparable (hsafe.delete hb hax) (Shore.down hs (break_le _ _ _)))

end Slice
end Gap.Source
