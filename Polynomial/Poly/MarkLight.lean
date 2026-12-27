import Poly.MarkCases
import Poly.MarkSingle

/-! # Per-member comparison prices for distinct and coincident exits

These adapt the light and unrestricted estimates to the bill of
the computed request table. -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {G : MGraph} {v : Fin n} {q : Bool}
  {s w : List ℕ} {P : Fin n → Finset X.Wire} {c : ℝ}


noncomputable section

theorem Target.mono {c' : ℝ} (h : Target X.a X.b (fiber k) q c) (hle : c ≤ c') :
    Target X.a X.b (fiber k) q c' := by
  obtain ⟨u,hu,t,ht,hs,hq,hm⟩ := h
  exact ⟨u,hu,t,ht,hs,hq,fun A B hc P hp => (hm A B hc P hp).trans hle⟩

theorem light (hk : ¬Contraction.Plain k)
    (hu : (X.outs k).card ≤ 2) (hi : X.Separate k)
    {e : X.Wire} (he : e ∈ X.outs k)
    (hh : ∀ d ∈ X.outs k, d ≠ e → (X.insideAt k (X.a d)).card ≤ 2) :
    Target X.a X.b (fiber k) q (base k + 2) := by
  let P := Missing.ports X.a X.b (fiber k)
  have mem (i) (hi : i ∈ fiber k) (d) (hd : d ∈ P i) : d ∈ X.outs k := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hi,hy⟩
  have hp (i) (hi' : i ∈ fiber k) : (P i).card ≤ 1 := by
    refine card_le_one.mpr fun f hf d hd => hi (mem _ hi' _ hf) (mem _ hi' _ hd) ?_
    exact (mem_filter.mp hf).2.1.trans (mem_filter.mp hd).2.1.symm
  have ht := (mem_filter.mp he).2.1
  have hs' : ¬ fiber k ⊆ (X.outs k).image X.a := by
    have h := three k hk
    intro h'
    have := (card_le_card h').trans card_image_le
    omega
  obtain ⟨s,hsm,hsn⟩ := not_subset.mp hs'
  have hne : s ≠ X.a e := fun h => hsn (mem_image.mpr ⟨e,he,h.symm⟩)
  have hz : P s = ∅ := eq_empty_iff_forall_notMem.mpr (fun d hd =>
    hsn (mem_image.mpr ⟨d,mem _ hsm d hd,(mem_filter.mp hd).2.1⟩))
  have hwide (i) (hi' : i ∈ fiber k) (hne' : i ≠ X.a e) :
      (P i).card ≤ 1 ∧ (i ∉ ({s} : Finset (Fin n)) → (X.insideAt k i).card + (P i).card ≤ 3) := by
    refine ⟨hp i hi',fun _ => ?_⟩
    by_cases he' : P i = ∅
    · rw [he',card_empty,add_zero]
      exact X.small k C.subcubic _ hi'
    obtain ⟨d,hd⟩ := ne_empty_iff_nonempty.mp he'
    have h₁ := (mem_filter.mp hd).2.1
    have h₂ := hh d (mem _ hi' _ hd) (fun h => hne' (h₁.symm.trans (congrArg X.a h)))
    rw [h₁] at h₂
    exact Nat.add_le_add h₂ (hp i hi')
  have hx : Missing.ports X.a X.b (fiber k) (X.a e) ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp he).2.2⟩⟩
  have hl := hp (X.a e) ht
  have h := Mandate.sites (q:=q) (fun e => (X.physical e).ne) (X.member k C.subcubic (three k hk))
    hsm ht hne (singleton_subset_iff.mpr hsm) (X.small k C.subcubic) hz (by simp) hwide
    (by change (P _).card ≤ 2;omega) (fun hh => by change (P _).card = 2 at hh;omega) (.inr hx)
  simp only [ite_eq_right hx,card_empty,Nat.cast_zero,mul_zero,sub_zero,card_singleton,
    Nat.cast_one,mul_one] at h
  exact h


theorem together (hk : ¬Contraction.Plain k) (h : X.Together k v)
    (hu : X.Through k) (hv : v ∈ fiber k) :
    Target X.a X.b (fiber k) q (base k + 2) := by

  let P := Missing.ports X.a X.b (fiber k)
  have eq : P v = X.outs k := by
    ext e
    exact ⟨fun he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1.symm ▸ hv,
      (mem_filter.mp he).2.2⟩,fun he =>
      mem_filter.mpr ⟨mem_univ _,h.2 _ he,(mem_filter.mp he).2.2⟩⟩
  have hz (i) (hi : i ∈ fiber k) (hne : i ≠ v) : P i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    exact hne (ha.symm.trans (h.2 e (mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hi,hb⟩)))
  have hs : ¬ fiber k ⊆ {v} := by
    intro hs
    have := card_le_card hs
    have := three k hk
    simp only [card_singleton] at *
    omega
  obtain ⟨s,hsm,hsn⟩ := not_subset.mp hs
  have hne := mt mem_singleton.mpr hsn
  have hw (i) (hi : i ∈ fiber k) (hne : i ≠ v) :
      (P i).card ≤ 1 ∧ (i ∉ ({s} : Finset (Fin n)) → (X.insideAt k i).card + (P i).card ≤ 3) := by
    rw [hz i hi hne,card_empty,add_zero]
    exact ⟨by decide,fun _ => X.small k C.subcubic _ hi⟩
  have hx : Missing.ports X.a X.b (fiber k) v ≠ ∅ := by
    change P v ≠ ∅
    rw [eq,ne_empty_iff_nonempty,← card_pos,h.1]
    decide
  have hh := Mandate.sites (q:=q) (fun e => (X.physical e).ne) (X.member k C.subcubic (three k hk))
    hsm hv hne (singleton_subset_iff.mpr hsm) (X.small k C.subcubic) (hz _ hsm hne)
    (by simp) hw (by change (P v).card ≤ 2;rw [eq,h.1])
    (fun _ => .inr (by change Circle.Stem.Safe _ _ _ (fun e => decide (e ∈ P v))
                       rw [eq];exact X.together_safe h hu hv)) (.inr hx)
  simp only [ite_eq_right hx,card_singleton,Nat.cast_one,mul_one,card_empty,Nat.cast_zero,mul_zero,sub_zero] at hh
  exact hh


theorem unrestricted (hk : ¬Contraction.Plain k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) :
    Target X.a X.b (fiber k) q (base k + 2 * (X.outs k).card) := by
  have hs := C.subcubic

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
  have h := Mandate.sites (q:=q) (fun e => (X.physical e).ne) (X.member k hs (three k hk))
    hsm ht hne hH (X.small k hs) hz (by simp [H]) hwide hlast (fun hh => .inl (hfinal hh)) (.inr hx)
  simp only [ite_eq_right hx,card_empty,Nat.cast_zero,mul_zero,sub_zero] at h
  apply Target.mono h
  have hle : (H.card : ℝ) ≤ (X.outs k).card := by
    exact_mod_cast calc
      H.card ≤ (R.image X.a).card + 1 := card_insert_le _ _
      _ ≤ R.card + 1 := Nat.add_le_add_right card_image_le _
      _ = _ := hr
  unfold base
  linarith


end
end Poly.Layout.Mandate
