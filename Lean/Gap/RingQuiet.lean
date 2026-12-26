import Gap.RingSolo

/-! # Sharp rounding on quiet members, including at the root -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}

attribute [local instance 2500] SetLike.instFintype
variable (X : Wiring C.packing G) (k : C.Piece)

open Slots
variable {t : V}

def EffectiveCorners :=
  ∀ i ∈ fiber k, C.Corner i → (X.insideAt k i).card = 2 → X.Active k i

theorem inactive_rate (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hd : X.Down k) (ht : t ∈ fiber k)
    (h₀ : ∀ e ∈ X.outs k, X.a e = t) (hu : (X.outs k).card ≤ 1)
    (ha : X.EffectiveCorners k)
    (hn : ∀ v ∈ fiber k, v ≠ t → ¬ X.Active k v)
    (he : R = if X.outs k = ∅ then {t} else ∅) :
    GateCan G X.a X.b (fiber k) R X.level (base k - 4 * R.card) := by
  have hk := nonplain_ring k hr
  have hp : Missing.ports X.a X.b (fiber k) t = X.outs k := by
    ext e
    constructor
    · intro h
      obtain ⟨_,he,hb⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ ht,hb⟩
    intro h
    exact mem_filter.mpr ⟨mem_univ _,h₀ _ h,(mem_filter.mp h).2.2⟩
  rcases X.rigid_or_shore k ht h₀ ha (fun i hi h _ => hn i hi h) with hg|⟨T,hT⟩
  · have hi (i) (hi : i ∈ fiber k) (hc : C.Corner i) : (X.insideAt k i).card = 3 := by
      apply (X.degree_range k hk i hi).resolve_left
      intro h
      by_cases h' : i = t
      · subst i
        exact X.no_lone_site k hn (ha _ hi hc h)
      exact hn i hi h' (ha _ hi hc h)
    obtain ⟨m,hm,hl⟩ := X.rigid_ring k hr _ hi hg
    have hres : Disjoint (fiber k) R → ∃ e ∈ X.outs k, (fun _ : X.Wire => true) e = true := by
      intro h
      by_cases h' : X.outs k = ∅
      · rw [he,ite_eq_left h'] at h
        exact (disjoint_left.mp h ht (mem_singleton_self _)).elim
      obtain ⟨e,he'⟩ := ne_empty_iff_nonempty.mp h'
      exact ⟨e,he',rfl⟩
    apply GateCan.mono (closed_at (r:=fun _ => true) X.physical hd hres
      (K:=Blocks.part C.packing (fiber k)) (fun _ _ h => C.packing_host h) hn hm)
    change 3 * length m + (∑ e ∈ X.outs k, price (fun _ => true) e) ≤ _
    by_cases h' : X.outs k = ∅
    · simpa [he,h'] using hl
    obtain ⟨e,h₁⟩ := card_eq_one.mp (show (X.outs k).card = 1 from
      le_antisymm hu (Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp h')))
    rw [he,ite_eq_right h',h₁,sum_singleton]
    simp only [card_empty,Nat.cast_zero,mul_zero,sub_zero,price,ite_true]
    linarith
  apply X.ring_shore k hr hex hd ht _ hT (by rw [hp];exact he)
  refine ⟨hp.symm ▸ hu,?_⟩
  intro v hv hvt
  have hz : Missing.ports X.a X.b (fiber k) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨_,he,hb⟩ := mem_filter.mp h
    exact hvt (he.symm.trans (h₀ _ (mem_filter.mpr ⟨mem_univ _,he.symm ▸ hv,hb⟩)))
  rw [hz,card_empty,add_zero]
  exact X.small k C.subcubic _ hv

end Gap.Ear.Wiring

