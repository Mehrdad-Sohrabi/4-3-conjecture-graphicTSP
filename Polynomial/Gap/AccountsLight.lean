import Gap.AccountsSeparated

/-! # Two different exits with at most one cubic site -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}

theorem light (k : C.Piece) (hk : ¬Contraction.Plain k) (hd : X.Down k)
    (hu : (X.outs k).card ≤ 2) (hi : X.Separate k)
    {e : X.Wire} (he : e ∈ X.outs k)
    (hh : ∀ d ∈ X.outs k, d ≠ e → (X.insideAt k (X.a d)).card ≤ 2) :
    X.pay k (base k + 2) := by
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
      (P i).card ≤ 1 ∧ (i ∉ ({s} : Finset V) → (X.insideAt k i).card + (P i).card ≤ 3) := by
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
  have h := Accounts.sites X.physical hd (X.member k C.subcubic (three k hk))
    hsm ht hne (singleton_subset_iff.mpr hsm) (X.small k C.subcubic) hz (by simp) hwide
    (by change (P _).card ≤ 2;omega) (fun hh => by change (P _).card = 2 at hh;omega)
  simp only [ite_eq_right hx,card_empty,Nat.cast_zero,mul_zero,sub_zero,card_singleton,
    Nat.cast_one,mul_one] at h
  exact h.gate

end Gap.Ear.Wiring
