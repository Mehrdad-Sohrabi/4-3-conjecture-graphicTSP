import Gap.AccountsTogether

/-! # A two-edge request at one site, including on a triangle -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}


variable {k : C.Piece} {v : V}

lemma together_light (hk : ¬Contraction.Plain k) (hd : X.Down k) (h : X.Together k v)
    (hu : X.Through k) (hv : v ∈ fiber k) : X.pay k (base k + 2) := by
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
      (P i).card ≤ 1 ∧ (i ∉ ({s} : Finset V) → (X.insideAt k i).card + (P i).card ≤ 3) := by
    rw [hz i hi hne,card_empty,add_zero]
    exact ⟨by decide,fun _ => X.small k C.subcubic _ hi⟩
  have hx : Missing.ports X.a X.b (fiber k) v ≠ ∅ := by
    change P v ≠ ∅
    rw [eq,ne_empty_iff_nonempty,← card_pos,h.1]
    decide
  have hh := Accounts.sites X.physical hd (X.member k C.subcubic (three k hk))
    hsm hv hne (singleton_subset_iff.mpr hsm) (X.small k C.subcubic) (hz _ hsm hne)
    (by simp) hw (by change (P v).card ≤ 2;rw [eq,h.1])
    (fun _ => .inr (by change Circle.Stem.Safe _ _ _ (fun e => decide (e ∈ P v))
                       rw [eq];exact X.together_safe h hu hv))
  simp only [ite_eq_right hx,card_singleton,Nat.cast_one,mul_one,card_empty,Nat.cast_zero,mul_zero,sub_zero] at hh
  exact hh.gate

lemma together_or_separate (k : C.Piece) (hu : (X.outs k).card ≤ 2) :
    X.Separate k ∨ ∃ v ∈ fiber k, X.Together k v := by
  by_cases hs : X.Separate k
  · exact .inl hs
  unfold Separate Set.InjOn at hs
  push Not at hs
  obtain ⟨e,he,d,hd,ha,hne⟩ := hs
  have heq : X.outs k = {e,d} := by
    exact (eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hd) : ({e,d} : Finset _) ⊆ X.outs k)
      (by rw [card_pair hne]; exact hu)).symm
  refine .inr ⟨_,(mem_filter.mp he).2.1,by rw [heq,card_pair hne],?_⟩
  intro i hi
  rw [heq,mem_insert,mem_singleton] at hi
  grind

end Gap.Ear.Wiring
