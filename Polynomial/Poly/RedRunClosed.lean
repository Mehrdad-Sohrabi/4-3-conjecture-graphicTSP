import Poly.RedRunWeakCases

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots Gap.Ear.Wiring

theorem red_protected_count (ht : X.ProtectedTriple k) : (X.outs k).card = 3 := by
  obtain ⟨_,_,e,d,f,he,hd,h₁,h₂,_⟩ := ht
  exact card_eq_three.mpr ⟨e,d,f,hd,fun h => h₂ (congrArg X.a h),
    fun h => h₂ (h₁.trans (congrArg X.a h)),he⟩

set_option maxHeartbeats 400000 in
theorem red_closed_alternative (hm : Normal X r) (ha : Mandate.Remaining X r k)
    (ho : ¬C.Ordinary k) (he : (X.outs k).card ≤ 2) (hx : ¬C.Exceptional k)
    (hf : ¬X.EffectiveCorners k) :
    (∃ t : ↥(fiber k), ∀ i ∈ corners C k, i ≠ t →
      (neigh (Contraction.inside k) i).card = 3) ∧
      (C.allowance k = 0 → (X.outs k).card = 2 → CanHold X k) := by
  obtain ⟨hc,hd⟩ := ring_shape ha ho
  unfold EffectiveCorners at hf
  push Not at hf
  obtain ⟨v,hv,hc',hd',hi⟩ := hf
  let t : ↥(fiber k) := ⟨v,hv⟩
  have hp : Mandate.ShortSource X k ∨ Mandate.ShortPair X k := by
    rcases hd with ⟨_,hh,_⟩|⟨_,_,hh|hh|⟨hr,e,d,f,he',h₁,h₂,h₃,ht,_⟩⟩
    · exact .inl hh
    · exact .inl hh
    · exact .inr hh
    have h := red_protected_count (X:=X) (k:=k)
      ⟨down hm.1 hm.2.1 k,hr,e,d,f,he',h₁,h₂,h₃,ht⟩
    omega
  by_cases hz : C.allowance k = 0
  · have he' := (hm.2.2.1.off hz v hv hc' hd').resolve_right hi
    obtain ⟨e,hmem,heq⟩ := mem_image.mp he'
    have hk : k ≠ r := by rintro rfl; simp [hm.1] at hmem
    have hsame (j) (hj : j ∈ X.outs k) : X.a j = v := by
      by_contra hn
      let z : ↥(fiber k) := ⟨_,(mem_filter.mp hj).2.1⟩
      have hne : t ≠ z := fun h => hn (congrArg Subtype.val h.symm)
      exact hi (X.linked_active C.subcubic hmem hj (p:=t) (q:=z) heq rfl hne (hm.2.2.2.1 k _ hmem _ hj))
    have hnot (h₂ : (X.outs k).card = 2) : ¬ X.Separate k := by
      intro hh
      have hde : (X.outs k).card ≤ 1 := card_le_one.mpr
        (fun i hi j hj => hh hi hj ((hsame i hi).trans (hsame j hj).symm))
      omega
    have hn : ¬ X.Free k := hp.elim (fun h => h.2.2) fun h => (hnot h.2.1.1 h.2.1.2.1).elim
    refine ⟨⟨t,?_⟩,?_⟩
    · intro i hci hi
      rw [X.vertex_measure k Subset.rfl i]
      refine (X.degree_range _ (nonplain_ring k hc.1) _ i.property).resolve_left ?_
      intro ht
      have nh : i.val ∉ (X.outs k).image X.a := by
        rintro hh
        obtain ⟨j,hj,h₁⟩ := mem_image.mp hh
        exact hi (Subtype.ext (h₁.symm.trans (hsame _ hj)))
      exact hn ⟨i.val,i.property,nh,ht,
        (hm.2.2.1.off hz _ i.property (mem_filter.mp hci).2 ht).resolve_left nh⟩
    intro _ h₂
    obtain ⟨_,hg⟩ := (hm.2.2.2.2 k hk ho).resolve_right (fun ht => by
      have := red_protected_count ht
      omega)
    exact Mandate.hold_same (down hm.1 hm.2.1 k) hv ⟨h₂,hsame⟩
      ((hg (nonplain_ring k hc.1) h₂).resolve_right (hnot h₂))
  have h₁ : 1 ≤ C.allowance k := by omega
  have hh := hp.resolve_left (fun h => hz h.2.1)
  have hn := Mandate.short_pair_sites hm.2.2.1 hh h₁
  have h₀ (x : Fin n) (hs : x ∈ fiber k) (hc : C.Corner x)
      (he : (X.insideAt k x).card = 2) : x ∈ C.designatedCorners k := by
    refine mem_filter.mpr ⟨hs,hc,?_⟩
    by_contra hi
    rw [insideAt,X.inner_card k _ hs] at he
    have h : x ∈ C.fixedSites k := mem_filter.mpr ⟨hs,hc,he,hi⟩
    simp [hn] at h
  refine ⟨⟨t,?_⟩,fun h => (hz h).elim⟩
  intro i hci hi
  rw [X.vertex_measure k Subset.rfl i]
  refine (X.degree_range _ (nonplain_ring k hc.1) _ i.property).resolve_left ?_
  intro h₂
  exact hi (Subtype.ext (card_le_one.mp ((C.designated_allowance hx).trans hc.2.2.1)
    _ (h₀ _ i.property (mem_filter.mp hci).2 h₂) _ (h₀ v hv hc' hd')))

end Poly.Layout.Physical
