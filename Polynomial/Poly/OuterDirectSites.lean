import Poly.OuterDirectOrder

/-! # Direct ordered pieces with zero, one, or two outgoing labels

This is the parity-preserving counterpart of Gap.Accounts.sites. -/
namespace Poly.Outer.Direct
open Finset Gap Gap.Labelled Gap.Missing Gap.Assembly Gap.Circle.Stem Gap.Accounts
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

theorem sites (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (hn : Separation.Nonseparable (induced a b S))
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (hH : H ⊆ S)
    (hdeg : ∀ v ∈ S, (Missing.inner a b S v).card ≤ 3)
    (hsz : ports a b S s = ∅)
    (hsource : s ∉ H → (Missing.inner a b S s).card = 2 ∧
      Safe a b s (fun e => decide (e ∈ Missing.inner a b S s)))
    (hwide : ∀ v ∈ S, v ≠ t → (ports a b S v).card ≤ 1 ∧
      (v ∉ H → (Missing.inner a b S v).card + (ports a b S v).card ≤ 3))
    (hlast : (ports a b S t).card ≤ 2)
    (hend : (ports a b S t).card = 2 → t ∈ H ∨ Safe a b t (fun e => decide (e ∈ ports a b S t))) :
    let R := if ports a b S t = ∅ then {t} else (∅ : Finset V)
    Direct.Can G a b S R rank (4 * (S.card : ℝ) + 2 * H.card - 4 * R.card) := by
  obtain ⟨A,B,f,hf,hdn,he,hnxt,hpr⟩ := rank_internal hg hn hs ht hst
  change exits A t = ports a b S t at he
  let R := if ports a b S t = ∅ then {t} else (∅ : Finset V)
  have hr : R ⊆ S := by unfold R; split <;> simp [ht]
  apply Direct.ordered hg ho hf _ hr hH f hdn
  intro v hv
  by_cases hvt : v = t
  · subst v
    refine ⟨by rw [he]; by_cases hx : ports a b S t = ∅ <;> simp [R,hx],?_,?_⟩
    · rw [he]; omega
    intro hw
    rw [he] at hw
    have h2 : (ports a b S t).card = 2 := by omega
    rcases hend h2 with h|h
    · rw [ite_eq_left h] at hw; omega
    exact ⟨_,h2,he.ge,hf.safe h⟩
  obtain ⟨e,he',hbes⟩ := hnxt v hv hvt
  have hae : A e = v := (mem_filter.mp he').2
  have hn' : exits A v ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨e,he'⟩
  let T := (exits A v).filter fun i => B i ∈ S
  have hsub : T ⊆ Missing.inner A B S v := by
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have ha := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl ha⟩,ha.symm ▸ hv,hk'⟩
  have hin : T ⊆ exits A v := filter_subset _ _
  have hrest : (exits A v).card ≤ T.card + (ports a b S v).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro k hk
    by_cases hi : B k ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,hi⟩)
    have ha : A k = v := (mem_filter.mp hk).2
    specialize hf k
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by grind⟩)
  have hdeg' : (Missing.inner A B S v).card ≤ 3 := by rw [hf.inner_eq]; exact hdeg v hv
  have hT := card_le_card hsub
  have hloop := fun d => (hf.host hg d).ne
  refine ⟨by simp [R,hn']; split <;> simp [hvt],?_⟩
  by_cases hvs : v = s
  · clear hae; subst v
    rw [hsz,card_empty] at hrest
    by_cases hm : s ∈ H
    · rw [ite_eq_left hm]
      refine ⟨by omega,?_⟩
      intro hw
      obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq (s:=T) (n:=2) (by omega)
      have hlt : U ⊂ Missing.inner A B S s :=
        ⟨hu.trans hsub,fun h => by have := card_le_card h; omega⟩
      exact ⟨U,internal_pair hloop (hf.bypass hn) hv hu' (hu.trans hin) hlt⟩
    obtain ⟨hs₂,hsafe⟩ := hsource hm
    rw [hf.inner_eq] at hT hsub
    refine ⟨by omega,?_⟩
    intro hw
    have eq := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨_,hs₂,eq ▸ hin,hf.safe hsafe⟩
  obtain ⟨d,hd',hbd⟩ := hpr v hv hvt hvs
  have had : A d ≠ v := fun hh => hloop d (hh.trans hbd.symm)
  have hlt : T ⊂ Missing.inner A B S v :=
    ⟨hsub,fun hh => had (mem_filter.mp (hin (hh hd'))).2⟩
  have hh := card_lt_card hlt
  obtain ⟨hp,hc⟩ := hwide v hv hvt
  by_cases hm : v ∈ H
  · rw [ite_eq_left hm]
    exact ⟨by omega,fun hw => ⟨T,internal_pair hloop (hf.bypass hn) hv (by omega) hin hlt⟩⟩
  specialize hc hm
  rw [← hf.inner_eq] at hc
  refine ⟨by omega,?_⟩
  intro hw
  have hi : B e ≠ v := hae ▸ (hloop e).symm
  have ht' : A d ∈ S := (mem_filter.mp hd').2.1
  refine ⟨exits A v,by omega,Subset.rfl,e,d,B e,A d,decide_eq_true he',
    decide_eq_false (fun hh => had (mem_filter.mp hh).2),.inl ⟨hae,rfl⟩,
    .inr ⟨hbd,rfl⟩,hf.bypass hn v hv _ hbes _ ht' hi had⟩

end
end Poly.Outer.Direct
