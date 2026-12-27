import Poly.TrimExit
import Poly.RedRunOptions

/-! # Departure requests in the critical terminal -/
namespace Poly.Layout.Physical.Remote
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Missing
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)} {e d f : X.Wire}


theorem red_exit_filter (X : Wiring C.packing G) {v : Fin n} (hv : v ∈ fiber k) :
    Missing.ports X.a X.b (fiber k) v = (X.outs k).filter fun e => X.a e = v := by
  ext e
  simp only [Missing.ports,Wiring.outs,outgoing,mem_filter,mem_univ,true_and]
  grind

theorem red_exit_same (hm : Normal X r) (he : ∀ i ∈ X.outs k, X.a i = p.val)
    (hc : (X.outs k).card ≤ 2) (ht : (X.outs k).card = 2 → X.Through k) :
    ExitShape X r k p p := by
  have hp : Missing.ports X.a X.b (fiber k) p.val = X.outs k := by
    rw [red_exit_filter X p.property,filter_eq_self.mpr he]
  have hi (v : Fin n) (hv : v ∈ fiber k) (hne : v ≠ p.val) :
      Missing.ports X.a X.b (fiber k) v = ∅ := by
    rw [red_exit_filter X hv]
    exact filter_eq_empty_iff.mpr fun i h h' => hne (h'.symm.trans (he _ h))
  refine ⟨hp.symm ▸ hc,?_,?_,fun i h hn => by rw [hi i h hn];simp,fun i h hn _ => hi i h hn⟩
  · rw [hp]
    exact fun h => X.together_safe ⟨h,he⟩ (ht h) p.property
  rw [hp]
  constructor
  · rintro rfl
    exact hm.1
  intro hh
  by_contra hn
  have := (hm.2.1 k hn).2
  simp [hh] at this

theorem red_exit_apart (hm : Normal X r) (he : e ∈ X.outs k) (hf : f ∈ X.outs k)
    (hp : X.a e = p.val) (hq : X.a f = q.val) (hne : p ≠ q)
    (ho : ∀ i ∈ X.outs k, X.a i = p.val ∨ X.a i = q.val)
    (hc : (X.outs k).card ≤ 3) (hs : ∀ i ∈ X.outs k, X.a i = q.val → i = f) :
    ExitShape X r k p q := by
  have hne' : p.val ≠ q.val := Subtype.val_injective.ne hne
  have hsf : (X.outs k).filter (fun i => X.a i = p.val) ⊆ (X.outs k).erase f := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun he => hne' (h'.symm.trans ((congrArg X.a he).trans hq)),h⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [red_exit_filter X p.property]
    have := card_le_card hsf
    rw [card_erase_of_mem hf] at this
    omega
  · intro _
    rw [← hp]
    exact Mandate.linked_ports (hm.2.2.2.1 k) he hf
      (fun h => hne' (hp.symm.trans (h.trans hq)))
  · rw [red_exit_filter X p.property]
    constructor
    · intro h
      have : X.outs k = ∅ := h.symm ▸ hm.1
      simp [this]
    intro h
    have h' : e ∈ (X.outs k).filter (fun i => X.a i = p.val) := mem_filter.mpr ⟨he,hp⟩
    simp [h] at h'
  · intro v hv hvp
    rw [red_exit_filter X hv]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact (hs i hi ((ho _ hi).resolve_left (fun h => hvp (hi'.symm.trans h)))).trans
      (hs j hj ((ho _ hj).resolve_left (fun h => hvp (hj'.symm.trans h)))).symm
  intro v hv h₁ h₂
  rw [red_exit_filter X hv]
  exact filter_eq_empty_iff.mpr fun i hi h => (ho _ hi).elim
    (fun h' => h₁ (h.symm.trans h')) (fun h' => h₂ (h.symm.trans h'))

end Poly.Layout.Physical.Remote
