import Gap.JoinOne

/-! # The ring prices remaining after applying the block and corner rules -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k r : C.Piece}


def CubicPair (X : Wiring C.packing G) (k : C.Piece) :=
  (X.outs k).card = 2 ∧ X.Separate k ∧
    ∀ e ∈ X.outs k, (X.insideAt k (X.a e)).card = 3

lemma full_rate (h : X.GoodAt k) (hg : TwoConnected G) (ha : X.ForestActive) (hl : X.LinkedExits k)
    (hpair : ¬Contraction.Plain k → (X.outs k).card = 2 → X.Through k ∨ X.Separate k)
    (hzero : C.RingMember k → ¬C.Exceptional k → C.allowance k = 0 →
      X.EffectiveCorners k → X.CubicPair k → X.MixRate k ∅ (base k)) :
    X.MixRate k ∅ (base k + 2 * C.allowance k) := by
  by_cases hr : C.RingMember k
  case neg => exact .inl (h.rate_nonring hg hr)
  obtain ⟨hd,h₁,h₂,_⟩ := h
  by_cases hx : C.Exceptional k
  · exact .inl (.inl (exceptional_price hx hd h₁ h₂))
  have hk := nonplain_ring _ hr
  have paid (hh : 1 ≤ C.allowance k) (h : X.MixRate k ∅ (base k + 2)) :
      X.MixRate k ∅ (base k + 2 * C.allowance k) := by
    apply h.mono
    have : (1:ℝ) ≤ C.allowance k := by exact_mod_cast hh
    linarith
  by_cases hn : 2 ≤ C.allowance k
  · left; left
    apply GateCan.mono (X.body_open k C.subcubic hk hd h₁ h₂)
    gcongr
    omega
  by_cases hu : (X.outs k).card = 1
  · obtain ⟨e,he⟩ := card_eq_one.mp hu
    have he' : e ∈ X.outs k := by simp [he]
    by_cases hz : C.allowance k = 0
    · have ho : ∀ d ∈ X.outs k, X.a d = X.a e := by simp [he]
      simpa [hz] using (X.sole_offsite hr hx hd (mem_filter.mp he').2.1 (ha.outside hz ho) ho hu).mix
    exact paid (by omega) (.inl (.inl (X.light _ hk hd h₂ (X.single_separate _ hu)
      he' (by simp [he]))))
  have h₂' : (X.outs k).card = 2 := by omega
  rcases X.together_or_separate k h₂ with hs|⟨v,hv,ht⟩
  · by_cases hz : C.allowance k = 0
    case neg => exact paid (by omega) (one_ring ha hr hx hl hd hs h₂' (by omega)).mix
    have he := ha.pair hz hl hs h₂'
    rw [hz,Nat.cast_zero,mul_zero,add_zero]
    by_cases hthin : X.ThinPair k
    · exact (X.thin_ring hr hx hd he h₂' hs hthin hl).mix
    refine hzero hr hx hz he ⟨h₂',hs,?_⟩
    intro e he
    apply (X.degree_range _ hk _ (mem_filter.mp he).2.1).resolve_left
    intro hh
    obtain ⟨d,hde⟩ := card_eq_one.mp (show ((X.outs k).erase e).card = 1 by
      rw [card_erase_of_mem he,h₂'])

    have h₀ : X.outs k = {e,d} := by rw [← hde,insert_erase he]
    apply hthin
    refine ⟨d,by simp [h₀],?_⟩
    intro f hf hne
    simp only [h₀,mem_insert,mem_singleton] at hf
    rw [hf.resolve_right hne,hh]
  have h₃ := (hpair hk h₂').resolve_right (by
    intro hi
    obtain ⟨e,d,hne,hout⟩ := card_eq_two.mp h₂'
    have he : e ∈ X.outs k := by simp [hout]
    have hd : d ∈ X.outs k := by simp [hout]
    exact hne (hi he hd ((ht.2 _ he).trans (ht.2 _ hd).symm)))
  by_cases hz : C.allowance k = 0
  · simpa [hz] using (X.together_offsite hr hx hd hv (ha.outside hz ht.2) ht h₃).mix
  exact paid (by omega) (.inl (.inl (X.together_light hk hd ht h₃ hv)))

end Gap.Ear.Wiring

