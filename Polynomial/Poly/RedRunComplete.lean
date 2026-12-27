import Poly.RedRunDepart

/-! # Exhaustive structural certificate for critical terminals with three or more active sites -/
namespace Poly.Layout.Physical.Remote
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Missing
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)} {e d f : X.Wire}


theorem red_depart_pair (hm : Normal X r) (hc : Mandate.Critical C k)
    (hs : 3 ≤ (activeVertices X k).card) (ho : X.outs k = {e,f})
    (hne : X.a e ≠ X.a f) (hfix : 1 ≤ C.allowance k → C.fixedSites k = ∅) :
    ∃ p q, RedDepart X r k p q := by
  have hie : e ∈ X.outs k := by simp [ho]
  have hif : f ∈ X.outs k := by simp [ho]
  let p : ↥(fiber k) := ⟨X.a e,(mem_filter.mp hie).2.1⟩
  let q : ↥(fiber k) := ⟨X.a f,(mem_filter.mp hif).2.1⟩
  have hn : p ≠ q := fun h => hne (congrArg Subtype.val h)
  have ha : X.Active k p.val :=
    X.linked_active C.subcubic hie hif rfl rfl hn (hm.2.2.2.1 k _ hie _ hif)
  have hb : X.Active k q.val :=
    X.linked_active C.subcubic hif hie rfl rfl hn.symm (hm.2.2.2.1 k _ hif _ hie)
  have hh (i) (hi : i ∈ X.outs k) : X.a i = p.val ∨ X.a i = q.val := by
    simp only [ho,mem_insert,mem_singleton] at hi
    exact hi.imp (congrArg X.a) (congrArg X.a)
  have hu : (X.outs k).card ≤ 3 := by
    rw [ho,card_pair (mt (congrArg X.a) hne)]
    decide
  have hx : RedScheme X k p q ∨ RedScheme X k q p := by
    by_cases h₀ : C.allowance k = 0
    · exact (red_choice_zero hm hc.1 h₀ hs hn ha hb hh).imp id And.right
    have hp : 1 ≤ C.allowance k := by omega
    exact (red_positive_pair hc hs hp (hfix hp) hn ha hb).imp
      (fun h => .inl (.inl h)) (fun h => .inl (.inl h))
  rcases hx with h|h
  · refine ⟨p,q,red_depart_apart hm hie hif rfl rfl hn hh hu ?_ h⟩
    intro i hi he
    simp only [ho,mem_insert,mem_singleton] at hi
    exact hi.resolve_left fun hi => hne ((congrArg X.a hi.symm).trans he)
  refine ⟨q,p,red_depart_apart hm hif hie rfl rfl hn.symm (fun i hi => (hh i hi).symm) hu ?_ h⟩
  intro i hi he
  simp only [ho,mem_insert,mem_singleton] at hi
  exact hi.resolve_right fun hi => hne (he.symm.trans (congrArg X.a hi))

theorem red_complete (hm : Normal X r) (ha : Mandate.Remaining X r k) (ho : ¬C.Ordinary k)
    (hs : 3 ≤ (activeVertices X k).card) : ∃ p q, RedDepart X r k p q := by
  obtain ⟨hc,hshort⟩ := ring_shape ha ho
  have same (p : ↥(fiber k)) (he : ∀ i ∈ X.outs k, X.a i = p.val)
      (hu : (X.outs k).card ≤ 2) (ht : (X.outs k).card = 2 → X.Through k) :
      ∃ p q, RedDepart X r k p q :=
    ⟨p,p,red_exit_same hm he hu ht,.inl (.inl (red_common_options hm ha ho hs p he)),.inl rfl⟩
  rcases hshort with ⟨hkr,_⟩|⟨hk,⟨hg,hp⟩|ht,hh⟩
  · obtain ⟨u,hu⟩ := Contraction.onto C.packing k
    have h₀ : X.outs k = ∅ := hkr.symm ▸ hm.1
    exact same ⟨_,mem_fiber.mpr hu⟩ (by simp [h₀]) (by simp [h₀]) (by simp [h₀])
  · have hu := hg.2.2.1
    by_cases h₂ : (X.outs k).card = 2
    · obtain ⟨e,f,hne,hout⟩ := card_eq_two.mp h₂
      by_cases he : X.a e = X.a f
      · have hie : e ∈ X.outs k := by simp [hout]
        have hif : f ∈ X.outs k := by simp [hout]
        refine same ⟨_,(mem_filter.mp hie).2.1⟩ ?_ hu ?_
        · intro i hi
          simp only [hout,mem_insert,mem_singleton] at hi
          exact hi.elim (congrArg X.a) fun h => (congrArg X.a h).trans he.symm
        intro _
        exact (hp (nonplain_ring _ hc.1) h₂).resolve_right fun h => hne (h hie hif he)
      refine red_depart_pair hm hc hs hout he ?_
      intro hpos
      rcases hh with hh|hh|⟨hr,e,d,f,he',h₁,h₂',h₃,ht,_⟩
      · have := hh.2.1
        omega
      · exact Mandate.short_pair_sites hm.2.2.1 hh hpos
      have := red_protected_count (X:=X) (k:=k)
        ⟨hg.1,hr,e,d,f,he',h₁,h₂',h₃,ht⟩
      omega
    obtain ⟨e,he⟩ := card_eq_one.mp (show (X.outs k).card = 1 by have := hg.2.1; omega)
    have hie : e ∈ X.outs k := by simp [he]
    exact same ⟨_,(mem_filter.mp hie).2.1⟩
      (fun i hi => congrArg X.a (by simpa [he] using hi)) hu (fun h => (h₂ h).elim)
  exact red_depart_triple hm hc hs ht

end Poly.Layout.Physical.Remote
