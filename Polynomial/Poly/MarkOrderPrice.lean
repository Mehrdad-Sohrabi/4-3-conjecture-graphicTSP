import Poly.MarkFree
import Gap.RingOrder

/-! # Direct implementation of the orderCost bound -/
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

theorem free_open (hf : X.Free k) (hk : ¬Contraction.Plain k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) :
    Target X.a X.b (fiber k) q (base k + 2 * ((X.outs k).card - 1 : ℕ)) := by
  have hs := C.subcubic
  let P := Missing.ports X.a X.b (fiber k)
  have mem (i) (hi : i ∈ fiber k) (e) (he : e ∈ P i) : e ∈ X.outs k := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hi,hy⟩
  obtain ⟨e,he⟩ := card_pos.mp hl
  have ht := (mem_filter.mp he).2.1
  let R := (X.outs k).erase e
  have hr : R.card + 1 = (X.outs k).card := card_erase_add_one he
  obtain ⟨s,hsm,hsn,hdeg,hac⟩ := hf
  have hne : s ≠ X.a e := fun h => hsn (mem_image.mpr ⟨e,he,h.symm⟩)
  have hz : P s = ∅ := eq_empty_iff_forall_notMem.mpr (fun d hd =>
    hsn (mem_image.mpr ⟨d,mem _ hsm d hd,(mem_filter.mp hd).2.1⟩))
  let H := R.image X.a
  have hH : H ⊆ fiber k := by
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
      hm ((mem_image.mpr ⟨d,hsub hh,(mem_filter.mp hh).2.1⟩)))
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
    exact (mem_image.mpr ⟨d,mem_erase.mpr
      ⟨mt mem_singleton.mpr hne,mem _ ht _ hd⟩,(mem_filter.mp hd).2.1⟩)
  have hx : Missing.ports X.a X.b (fiber k) (X.a e) ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp he).2.2⟩⟩
  have h := Mandate.sites (q:=q) (fun e => (X.physical e).ne) (X.member k hs (three k hk))
    hsm ht hne hH (X.small k hs) hz (fun _ => ⟨hdeg,hac⟩) hwide hlast (fun hh => .inl (hfinal hh)) (.inr hx)
  simp only [ite_eq_right hx,card_empty,Nat.cast_zero,mul_zero,sub_zero] at h
  apply Target.mono h
  have hle : H.card ≤ (X.outs k).card - 1 := by
    have hh : H.card ≤ R.card := card_image_le
    omega
  unfold base
  gcongr

theorem order_rate (hk : ¬Contraction.Plain k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) :
    Target X.a X.b (fiber k) q (base k + 2 * X.orderCost k) := by
  unfold orderCost
  by_cases hs : X.regularExits k
  · rw [ite_eq_left hs,add_zero]
    rcases hs with ⟨hi,e,he,hh⟩|⟨⟨v,hv,hp⟩,ht⟩
    · by_cases hf : X.Free k
      · simpa [hf] using free_at (q:=q) hk hu hi hf he hh
      simpa [hf] using light (q:=q) hk hu hi he hh
    by_cases hf : X.Free k
    · simpa [hf] using free_together (q:=q) hk hp hf ht hv
    simpa [hf] using together (q:=q) hk hp ht hv
  rw [ite_eq_right hs]
  by_cases hf : X.Free k
  · rw [ite_eq_left hf,zero_add]
    apply Target.mono (free_open (q:=q) hf hk hl hu)
    gcongr
    omega
  rw [ite_eq_right hf]
  apply Target.mono (unrestricted (q:=q) hk hl hu)
  gcongr



theorem order_price (hg : TwoConnected M) (ha : X.GoodAt k)
    (hp : Contraction.Plain k ∨ X.orderCost k ≤ C.allowance k) :
    Price X k false (base k + 2 * C.allowance k) := by
  by_cases hk : Contraction.Plain k
  · exact good_price hg ha (.inl hk)
  refine .inl ⟨hk,Target.mono (order_rate hk ha.2.1 ha.2.2.1) ?_⟩
  have h := hp.resolve_left hk
  gcongr

end
end Poly.Layout.Mandate
