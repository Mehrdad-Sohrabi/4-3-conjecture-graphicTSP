import Gap.PivotTrunk

/-! # Zero surcharge on every cycle of length at least four with a bypass -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}

lemma exact_circle (X : Wiring C.packing G) (hk : C.circlePart k) (v) (hv : v ∈ fiber k) :
    (X.insideAt k v).card = 2 := by
  rw [insideAt,X.inner_card k v hv,hk.1 v hv]

lemma ordered_circle {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    (hk : C.circlePart k) (ho : X.Down k) {e d : X.Wire} (heq : X.outs k = {e,d})
    (hne : X.a e ≠ X.a d) {v : V} (hv : v ∈ fiber k)
    (hve : v ≠ X.a e) (hvd : v ≠ X.a d) (ha : X.Active k v) :
    X.pay k (base k) := by
  have he : e ∈ X.outs k := heq.symm ▸ mem_insert_self _ _
  have hi := (mem_filter.mp he).2
  let P := Missing.ports X.a X.b (fiber k)
  have sub (i) (h : i ∈ fiber k) (f) (hf : f ∈ P i) : (f = e ∨ f = d) ∧ X.a f = i := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hf
    have hmem : f ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,hx.symm ▸ h,hy⟩
    rw [heq,mem_insert,mem_singleton] at hmem
    exact ⟨hmem,hx⟩
  have hb (i) (h : i ∈ fiber k) : (P i).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    have h₁ := sub _ h f hf
    have h₂ := sub _ h g hg
    grind
  have hs : P v = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro f hf
    have h := sub _ hv f hf
    grind
  have hne' : P (X.a e) ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,hi.2⟩⟩
  have hn := X.member k C.subcubic (le_trans (by decide) (hk.2))
  have hw (i) (h : i ∈ fiber k) : (X.insideAt k i).card ≤ 3 := by rw [X.exact_circle hk _ h];decide
  have ht := Accounts.sites X.physical ho hn hv hi.1 hve (empty_subset _)
    hw hs (fun _ => ⟨X.exact_circle hk _ hv,ha⟩)
    (fun i h _ => ⟨hb _ h,fun _ => by
      change (X.insideAt k i).card + (P i).card ≤ 3
      rw [X.exact_circle hk _ h]
      have := hb i h
      omega⟩)
    ((hb _ hi.1).trans (by decide))
    (fun hh => False.elim ((show (P (X.a e)).card ≠ 2 by have := hb _ hi.1; omega) hh))
  dsimp only at ht
  change Missing.ports X.a X.b (fiber k) (X.a e) ≠ ∅ at hne'
  simp only [ite_eq_right hne',card_empty,Nat.cast_zero,mul_zero,add_zero,sub_zero] at ht
  exact ht.gate

theorem circle_rate (X : Wiring C.packing G) (ho : C.circlePart k)
    (hd : X.Down k) (h₂ : (X.outs k).card = 2) (hu : X.Through k) :
    X.Rate k ∅ (base k) := by
  rcases X.together_or_separate k h₂.le with hs|⟨v,hv,hh⟩
  · obtain ⟨e,d,hne,heq⟩ := card_eq_two.mp h₂
    have hn : X.a e ≠ X.a d := fun h => hne (hs (by rw [heq];simp) (by rw [heq];simp) h)
    by_cases ha : ∃ v ∈ fiber k, v ≠ X.a e ∧ v ≠ X.a d ∧ X.Active k v
    · obtain ⟨v,hv,h₁,h₂,ha⟩ := ha
      exact .inl (X.ordered_circle ho hd heq hn hv h₁ h₂ ha)
    push Not at ha
    exact .inr ⟨⟨⟨e,d,heq,hn,hu,X.exact_circle ho,ha⟩⟩,hd,ho.2,rfl,le_rfl⟩
  exact .inl (X.together_cycle ho hd hh hu hv)

end Gap.Ear.Wiring
