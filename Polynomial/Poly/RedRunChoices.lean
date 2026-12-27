import Poly.RedRunScheme

/-! # Full choice at every pair of active departure sites without allowance -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)}


theorem red_choice_active (hr : C.RingMember k) (hf : X.EffectiveCorners k)
    (hne : p ≠ q) (hh : RedHot X k p q)
    (hS : ∃ S, p ∉ S ∧ q ∉ S ∧ Rich (Contraction.inside k) S) :
    RedChoice X k p q := by
  have hn := nonplain_ring k hr
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hb := X.internal_connected k hn
  have dq := X.degree_range k hn q.val q.property
  rw [← X.vertex_measure k Subset.rfl q] at dq
  have hact (i) (hi : i ∈ corners C k) := X.active_corners hf i (mem_filter.mp hi).2
  rcases dq with dq|dq
  · obtain ⟨S,hp,hq,hs⟩ := hS
    obtain ⟨Z,hz,hm,hz'⟩ := minimize_rich hb hp hs
    have hpz : p ∉ Z := fun h => hp (hz h)
    have hqz : q ∉ Z := fun h => hq (hz h)
    obtain ⟨J,hj,hj',c,hc,h₂,he⟩ := hm.localize (A:=fun i => X.Active k i.val) hd
      (fun i _ => ring_pair hn i) (fun i _ => hact i) (hh Z hpz hqz hz')
    exact red_choice_run hne (.inl ⟨J,hj.1,hj',.inl
      ⟨c,⟨ne_of_mem_of_not_mem hc hpz,ne_of_mem_of_not_mem hc hqz⟩,he,h₂,
        by rw [hj.neigh_eq hqz,dq]⟩⟩)
  exact red_choice_run hne (RedPlan.hot_outer hb hd (ring_pair hn) hact dq hh hS hne)

theorem red_choice_zero (hm : Normal X r) (hr : C.RingMember k)
    (h₀ : C.allowance k = 0) (hs : 3 ≤ (activeVertices X k).card)
    (hne : p ≠ q) (hp : X.Active k p.val) (hq : X.Active k q.val)
    (ho : ∀ e ∈ X.outs k, X.a e = p.val ∨ X.a e = q.val) :
    RedChoice X k p q := by
  have he : ¬C.Exceptional k := fun h => by have := C.exceptional_allowance h; omega
  have hf : X.EffectiveCorners k := by
    intro i hi hc h₂
    rcases hm.2.2.1.off h₀ i hi hc h₂ with hh|hh
    · obtain ⟨e,hmem,rfl⟩ := mem_image.mp hh
      rcases ho e hmem with h|h
      · exact h.symm ▸ hp
      exact h.symm ▸ hq
    exact hh
  by_cases hh : RedHot X k p q
  · by_cases hS : ∃ S, p ∉ S ∧ q ∉ S ∧ Rich (Contraction.inside k) S
    · exact red_choice_active hr hf hne hh hS
    obtain ⟨c,hc⟩ := red_candidate hs p q
    exact red_choice_flat hr he hf hne hc hS
  exact (red_cold_rate hr he hf hs hne hh).imp Or.inl (fun h => ⟨h.1,.inl h.2⟩)

end Poly.Layout.Physical
