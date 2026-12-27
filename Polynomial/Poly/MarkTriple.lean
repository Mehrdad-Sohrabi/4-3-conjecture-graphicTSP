import Poly.MarkLinked

/-! # The order bound for two coincident exits and one more at a second site

At the sink the linked third outlet makes the prescribed pair safe. The
two possible surcharges come from the source and the other outlet. -/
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
variable {e d f : X.Wire}

def surcharge (X : Wiring C.packing M) (k : C.Piece) (f : X.Wire) : ℕ :=
  (if X.Free k then 0 else 1) + (if (X.insideAt k (X.a f)).card ≤ 2 then 0 else 1)

theorem triple_target (hl : X.LinkedExits k)
    (hout : X.outs k = {e,d,f}) (he : X.a e = X.a d) (hne : X.a e ≠ X.a f) :
    Target X.a X.b (fiber k) q (base k + 2 * surcharge X k f) := by
  let P := Missing.ports X.a X.b (fiber k)
  have ie : e ∈ X.outs k := by simp [hout]
  have iff' : f ∈ X.outs k := by simp [hout]
  have hv := (mem_filter.mp ie).2.1
  have hw := (mem_filter.mp iff').2.1
  have hk : ¬Contraction.Plain k := fun hh => hne (hh _ _ (mem_fiber.mp hv) (mem_fiber.mp hw))
  have h₃ := three k hk
  have mem (i) (hi : i ∈ fiber k) (g) (hg : g ∈ P i) : g ∈ X.outs k := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hi,hy⟩
  obtain ⟨s,hs,ho,hactive⟩ : ∃ s ∈ fiber k, s ∉ (X.outs k).image X.a ∧
      (X.Free k → (X.insideAt k s).card = 2 ∧ X.Active k s) := by
    by_cases hf : X.Free k
    · obtain ⟨s,hs,ho,h⟩ := hf
      exact ⟨s,hs,ho,fun _ => h⟩
    have hh : ((X.outs k).image X.a).card ≤ 2 := by simp [hout,← he,hne]
    obtain ⟨s,hs,ho⟩ := not_subset.mp (show ¬ fiber k ⊆ (X.outs k).image X.a from
      fun h => by have := card_le_card h; omega)
    exact ⟨s,hs,ho,fun h => (hf h).elim⟩
  have hst : s ≠ X.a e := fun h => ho (mem_image.mpr ⟨e,ie,h.symm⟩)
  have hsz : P s = ∅ := eq_empty_iff_forall_notMem.mpr fun g hg =>
    ho (mem_image.mpr ⟨g,mem _ hs g hg,(mem_filter.mp hg).2.1⟩)
  let U : Finset (Fin n) := if X.Free k then ∅ else {s}
  let V : Finset (Fin n) := if (X.insideAt k (X.a f)).card ≤ 2 then ∅ else {X.a f}
  let H := U ∪ V
  have hH : H ⊆ fiber k := by
    apply union_subset
    · unfold U; split <;> simp [hs]
    unfold V; split <;> simp [hw]
  have hsrc (hn : s ∉ H) : (X.insideAt k s).card = 2 ∧ X.Active k s := by
    apply hactive
    by_contra h
    exact hn (mem_union_left _ (by simp [U,h]))
  have hwide (i) (hi : i ∈ fiber k) (hi' : i ≠ X.a e) :
      (P i).card ≤ 1 ∧ (i ∉ H → (X.insideAt k i).card + (P i).card ≤ 3) := by
    have hsub : P i ⊆ {f} := by
      intro g hg
      have h := mem i hi _ hg
      have h' := (mem_filter.mp hg).2.1
      simp only [hout,mem_insert,mem_singleton] at h
      rw [mem_singleton]
      grind
    have h₁ : (P i).card ≤ 1 := (card_le_card hsub).trans (by simp)
    refine ⟨h₁,fun hn => ?_⟩
    by_cases h : P i = ∅
    · rw [h,card_empty,add_zero]
      exact X.small k C.subcubic _ hi
    obtain ⟨g,hg⟩ := ne_empty_iff_nonempty.mp h
    have heq : X.a f = i := (mem_singleton.mp (hsub hg)) ▸ (mem_filter.mp hg).2.1
    have h₂ : (X.insideAt k i).card ≤ 2 := by
      by_contra hh
      exact hn (mem_union_right _ (by simp [V,heq,hh]))
    omega
  have ht : P (X.a e) ⊆ {e,d} := by
    intro g hg
    have h := mem _ hv g hg
    have h' := (mem_filter.mp hg).2.1
    simp only [hout,mem_insert,mem_singleton] at h ⊢
    grind
  have hlast : (P (X.a e)).card ≤ 2 :=
    (card_le_card ht).trans ((card_insert_le _ _).trans (by simp))
  have hx : Missing.ports X.a X.b (fiber k) (X.a e) ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp ie).2.2⟩⟩
  have h := Mandate.sites (q:=q) (fun e => (X.physical e).ne) (X.member k C.subcubic h₃)
    hs hv hst hH (X.small k C.subcubic) hsz hsrc hwide hlast
    (fun _ => .inr (linked_ports hl ie iff' hne)) (.inr hx)
  simp only [ite_eq_right hx,card_empty,Nat.cast_zero,mul_zero,sub_zero] at h
  have hle : H.card ≤ surcharge X k f := by
    apply le_trans (card_union_le U V)
    unfold U V surcharge
    split <;> split <;> simp
  apply Target.mono h
  unfold base
  gcongr

theorem triple_price (hl : X.LinkedExits k) (ht : X.ProtectedTriple k)
    (hc : ∀ e d f, X.outs k = {e,d,f} → e ≠ d → X.a e = X.a d → X.a e ≠ X.a f →
      X.a e ∈ C.fixedSites k → surcharge X k f ≤ C.allowance k) :
    Price X k false (base k + 2 * C.allowance k) := by
  obtain ⟨_,hr,e,d,f,hout,hd,he,hne,hf⟩ := ht
  have h := hc _ _ _ hout hd he hne hf
  refine .inl ⟨nonplain_ring _ hr, Target.mono (triple_target hl hout he hne) ?_⟩
  gcongr

end
end Poly.Layout.Mandate
