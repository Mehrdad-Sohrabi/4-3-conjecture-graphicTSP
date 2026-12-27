import Poly.RedRunHot2

/-! # Choosing an ordering after the two sinks have disconnected the interior -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Lines
open scoped Classical

namespace RedPlan
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {p c a x y q : V} {C U Y Z S : Finset V} {act : V → Prop}


theorem wide (h : Slice G p a U) (hg : Components G p a C act)
    (hn : ¬ Interior G p a) (hc : c ∈ U) (he : act c)
    (h₂ : 2 ≤ (neigh G a ∩ U).card) : (neigh G a).card = 3 ∧ Single G act p a := by
  obtain ⟨Y,hY,hy,hd⟩ := h.other hn
  obtain ⟨h₁,h₃⟩ := (h.rev.bounds hg.rev ⟨c,hc⟩ hY.rev hy hd).2.2 h₂
  obtain ⟨H,hh,i,hi,he,hU,hg',hi',ht⟩ := h.prepare hg hY hy hd hc he
  exact ⟨h₃,(slice_single hU hg' hi hi' (by rwa [ht]) he).mono hh⟩

theorem separate (h : Components G p a C act) (hc : Inner p a c)
    (he : act c) (hn : ¬ Interior G p a) : Run G act p a := by
  obtain ⟨U,hu,hcu⟩ := Slice.exists_of_inner G hc
  by_cases hsmall : Shore.d G U ≤ 2
  · have h₂ := hu.thin h hsmall _ hcu
    by_cases ha : (neigh G a).card = 2
    · exact .inl ⟨_,le_rfl,h.base,.inl ⟨c,hc,he,h₂,ha⟩⟩
    have h₃ : (neigh G a).card = 3 := by
      have hl := h.base {a} a (mem_univ _) (mem_singleton_self _) p (mem_univ _)
        (mt mem_singleton.mp h.ne)
      rw [Shore.singleton] at hl
      have hu' : (neigh G a).card ≤ 3 := h.cubic a
      omega
    refine hot_ready hu h.ne h.base h.cubic hcu he h₂ h₃
      (fun i _ => h.pair i) (fun i _ => h.active i) ?_
    rintro S _ hp ha ⟨hs,i,hi,h₃⟩
    have := h.away S hp ha i hi h₃
    omega
  by_cases h₂ : 2 ≤ (neigh G a ∩ U).card
  · exact .inl (wide hu h hn hcu he h₂).2
  have hn' : ¬ Interior G a p := by
    intro h'
    exact hn (fun P hP i j hi hj =>
      h' P (fun u v hu hv => hP u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩)
        i j ⟨hi.2,hi.1⟩ ⟨hj.2,hj.1⟩)
  rw [hu.boundary h.ne] at hsmall
  exact .inr (.inl (wide hu.rev h.rev hn' hcu he (by omega)))

end RedPlan
end Poly.Layout.Physical
