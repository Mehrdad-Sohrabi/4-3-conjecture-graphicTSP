import Poly.MatchLaminar

/-! # An odd cut is witnessed by a pair minimum -/
namespace Poly.Matching.Cuts
open Finset
variable {V : Type} [DecidableEq V] {r : V} {f : Finset V → ℚ}
  {A B S : Finset V} {u v x y : V}
variable {L : List (Finset V)} {U : Finset V}

structure Pool (r : V) (f : Finset V → ℚ) (L : List (Finset V)) : Prop where
  good : ∀ A ∈ L, Candidate r f A
  pairs : ∀ u v, u ≠ v → ∃ A ∈ L, Best r f A u v

theorem restrict_even (hf : Canonical f) (hl : Pool r f L)
    (h : ∀ A ∈ L, f A ≤ f S → (U ∩ A).card % 2 = 0)
    (ha : A ∈ L) (ha' : f A ≤ f S) (hb : B ∈ L) (hb' : f B ≤ f S) :
    (U ∩ A ∩ B).card % 2 = 0 := by
  rw [inter_assoc]
  rcases nested hf (hl.good _ ha) (hl.good _ hb) with h'|h'|h'
  · rw [inter_eq_left.mpr h']
    exact h _ ha ha'
  · rw [inter_eq_right.mpr h']
    exact h _ hb hb'
  simp [disjoint_iff_inter_eq_empty.mp h']

theorem parity (hf : Canonical f) (hl : Pool r f L) (hs : r ∉ S)
    (hu : U.card % 2 = 0) (ho : (U ∩ S).card % 2 = 1)
    (h : ∀ A ∈ L, f A ≤ f S → (U ∩ A).card % 2 = 0) : False := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have he := card_sdiff_add_card_inter U S
    obtain ⟨u,h₁⟩ := card_pos.mp (show 0 < (U ∩ S).card by omega)
    obtain ⟨v,h₂⟩ := card_pos.mp (show 0 < (U \ S).card by omega)
    obtain ⟨hu',hus⟩ := mem_inter.mp h₁
    obtain ⟨hv',hvs⟩ := mem_sdiff.mp h₂
    obtain ⟨A,ha,hA⟩ := hl.pairs u v (ne_of_mem_of_not_mem hus hvs)
    have hle := hA.least S hs (.inl ⟨hus,hvs⟩)
    have ha' := h _ ha hle
    have hin : U ∩ A ⊂ U := by
      refine ⟨inter_subset_left,fun ht => ?_⟩
      rcases hA.split with h|h
      · exact h.2 (mem_inter.mp (ht hv')).2
      exact h.2 (mem_inter.mp (ht hu')).2
    have hout : U \ A ⊂ U := by
      refine ⟨sdiff_subset,fun ht => ?_⟩
      rcases hA.split with h|h
      · exact (mem_sdiff.mp (ht hu')).2 h.1
      exact (mem_sdiff.mp (ht hv')).2 h.1
    have hi := fun B hb hb' => restrict_even hf hl h ha hle (B:=B) hb hb'
    have heq (B : Finset V) :
        ((U \ A) ∩ B).card + (U ∩ A ∩ B).card = (U ∩ B).card := by
      rw [show (U \ A) ∩ B = (U ∩ B) \ A by ext; simp; tauto,
        show U ∩ A ∩ B = (U ∩ B) ∩ A by ext; simp; tauto]
      exact card_sdiff_add_card_inter _ _
    by_cases hq : (U ∩ A ∩ S).card % 2 = 1
    · exact ih _ hin ha' hq hi
    apply ih _ hout (by have := card_sdiff_add_card_inter U A; omega)
      (by have := heq S; omega)
    intro B hb hb'
    have h₁ := heq B
    have h₂ := h _ hb hb'
    have h₃ := hi _ hb hb'
    omega

theorem odd_min [Fintype V] (he : Even (Fintype.card V)) (hf : Canonical f)
    (hl : Pool r f L) (hs : r ∉ S) (ho : Odd S.card) :
    ∃ A ∈ L, Odd A.card ∧ f A ≤ f S := by
  by_contra! hn
  refine parity hf hl hs (U:=univ) (by simpa using Nat.even_iff.mp he)
    (by simpa using Nat.odd_iff.mp ho) ?_
  intro A ha hle
  have hu : ¬Odd A.card := fun h => (hn A ha h).not_ge hle
  rw [Nat.odd_iff] at hu
  rw [univ_inter]
  omega

end Poly.Matching.Cuts
