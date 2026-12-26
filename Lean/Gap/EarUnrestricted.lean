import Gap.EarClassify

/-! # Pricing arbitrary members encountered by the mixed ear construction -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Accounts Missing Contraction Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) (k : Member M)

/-- A plain member reserves one exit and pays half price for the other. -/
theorem plain_open (hk : Contraction.Plain k) (hd : X.Down k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) :
    X.pay k (base k + 2 * ((X.outs k).card - 1 : ℕ)) := by
  obtain ⟨v,hv⟩ := Contraction.onto M k
  have hs : fiber k = {v} := by
    ext w
    exact ⟨fun hw => mem_singleton.mpr (hk _ _ (mem_fiber.mp hw) hv),
      fun h => by rw [mem_singleton.mp h]; exact mem_fiber.mpr hv⟩
  have hn (e : X.Wire) (ha : X.a e ∈ fiber k) (hb : X.b e ∈ fiber k) : False :=
    (X.physical e).ne (hk _ _ (mem_fiber.mp ha) (mem_fiber.mp hb))
  have hz : Labelled.exits X.a v = X.outs k := by
    ext e
    simp only [Labelled.exits,outs,outgoing,mem_filter,mem_univ,true_and]
    exact ⟨fun he => ⟨by simp [hs,he],hn e (by simp [hs,he])⟩,fun hh => hk _ _ (mem_fiber.mp hh.1) hv⟩
  let H := if (X.outs k).card = 2 then fiber k else ∅
  have hf : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hr : Missing.Ready X.a X.b (fiber k) ∅ H := by
    intro w hw
    rw [hk _ _ (mem_fiber.mp hw) hv,hz]
    refine ⟨by simp only [notMem_empty, false_iff]; exact ne_empty_iff_nonempty.mpr (card_pos.mp hl),by omega,?_⟩
    intro hw'
    by_cases h : (X.outs k).card = 2
    · rw [ite_eq_left (show v ∈ H by simp [H,h,hs])] at hw'
      omega
    omega
  have hc : H.card = (X.outs k).card - 1 := by
    unfold H
    split
    · rw [hs,card_singleton];omega
    rw [card_empty];omega
  have h := Accounts.ordered X.physical hd hf hr (empty_subset _)
    (by unfold H;split <;> simp) (fun _ => 0) (fun e ha hb => (hn e ha hb).elim)
  rw [hc] at h
  apply GateCan.mono h.gate
  simp [base]

/-- One extra source and at most one additional charged site. -/
theorem body_open (hs : Subcubic M) (hk : ¬Contraction.Plain k) (hd : X.Down k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) :
    X.pay k (base k + 2 * (X.outs k).card) := by
  let P := Missing.ports X.a X.b (fiber k)
  have mem (i) (hi : i ∈ fiber k) (e) (he : e ∈ P i) : e ∈ X.outs k := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hi,hy⟩
  obtain ⟨e,he⟩ := card_pos.mp hl
  have ht := (mem_filter.mp he).2.1
  let R := (X.outs k).erase e
  have hr : R.card + 1 = (X.outs k).card := card_erase_add_one he
  have hs' : ¬ fiber k ⊆ (X.outs k).image X.a := by
    have h := three k hk
    intro hh
    have := (card_le_card hh).trans card_image_le
    omega
  obtain ⟨s,hsm,hsn⟩ := not_subset.mp hs'
  have hne : s ≠ X.a e := fun h => hsn (mem_image.mpr ⟨e,he,h.symm⟩)
  have hz : P s = ∅ := eq_empty_iff_forall_notMem.mpr (fun d hd =>
    hsn (mem_image.mpr ⟨d,mem _ hsm d hd,(mem_filter.mp hd).2.1⟩))
  let H := insert s (R.image X.a)
  have hH : H ⊆ fiber k := by
    apply insert_subset hsm
    intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (mem_erase.mp hd).2).2.1
  have hwide (i) (hi : i ∈ fiber k) (hne' : i ≠ X.a e) :
      (P i).card ≤ 1 ∧ (i ∉ H → (X.insideAt k i).card + (P i).card ≤ 3) := by
    have hsub : P i ⊆ R := by
      intro d hh
      refine mem_erase.mpr ⟨?_,mem i hi _ hh⟩
      intro hd
      exact hne' (((mem_filter.mp hh).2.1).symm.trans (congrArg X.a hd))
    refine ⟨(card_le_card hsub).trans (by omega),?_⟩
    intro hm
    have heq : P i = ∅ := eq_empty_iff_forall_notMem.mpr (fun d hh =>
      hm (mem_insert_of_mem (mem_image.mpr ⟨d,hsub hh,(mem_filter.mp hh).2.1⟩)))
    rw [heq,card_empty,add_zero]
    exact X.small k hs _ hi
  have hlast : (P (X.a e)).card ≤ 2 := (card_le_card (mem _ ht)).trans hu
  have hfinal (hh : (P (X.a e)).card = 2) : X.a e ∈ H := by
    have hn : ¬ P (X.a e) ⊆ {e} := by
      intro he
      have := card_le_card he
      rw [card_singleton] at this
      omega
    obtain ⟨d,hd,hne⟩ := not_subset.mp hn
    exact mem_insert_of_mem (mem_image.mpr ⟨d,mem_erase.mpr
      ⟨mt mem_singleton.mpr hne,mem _ ht _ hd⟩,(mem_filter.mp hd).2.1⟩)
  have hx : Missing.ports X.a X.b (fiber k) (X.a e) ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp he).2.2⟩⟩
  have h := Accounts.sites X.physical hd (X.member k hs (three k hk))
    hsm ht hne hH (X.small k hs) hz (by simp [H]) hwide hlast (fun hh => .inl (hfinal hh))
  simp only [ite_eq_right hx,card_empty,Nat.cast_zero,mul_zero,sub_zero] at h
  apply GateCan.mono h.gate
  have hle : (H.card : ℝ) ≤ (X.outs k).card := by
    exact_mod_cast calc
      H.card ≤ (R.image X.a).card + 1 := card_insert_le _ _
      _ ≤ R.card + 1 := Nat.add_le_add_right card_image_le _
      _ = _ := hr
  unfold base
  linarith

end Gap.Ear.Wiring
