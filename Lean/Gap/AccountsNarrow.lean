import Gap.AccountsShorePrice

/-! # Selecting a two-edge shore with no smaller cubic shore -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {Z U T : Finset V}


def Sturdy (a b : E → V) (S : Finset V) : Prop :=
  ∀ U ⊂ S, U.Nonempty → 2 ≤ (crosses a b S U).card

def Branching (a b : E → V) (S Z : Finset V) : Prop :=
  ∃ v ∈ Z, (Missing.inner a b S v).card = 3

structure Narrow (a b : E → V) (S Z : Finset V) : Prop where
  sub : Z ⊂ S
  branch : Branching a b S Z
  size : (crosses a b S Z).card = 2
  minimal : ∀ U ⊂ Z, Branching a b S U → 3 ≤ (crosses a b S U).card

omit [Fintype V] [DecidableEq E] in
theorem select_narrow (hs : Sturdy a b S) (ht : T ⊂ S) (hb : Branching a b S T)
    (hc : (crosses a b S T).card ≤ 2) : ∃ Z ⊆ T, Narrow a b S Z := by
  let D := T.powerset.filter fun U => Branching a b S U ∧ (crosses a b S U).card ≤ 2
  obtain ⟨Z,hz,hmin⟩ := exists_min_image D card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hb,hc⟩⟩
  obtain ⟨hzt,hbz,hcz⟩ := mem_filter.mp hz
  have hzt := mem_powerset.mp hzt
  have hzs := Finset.ssubset_of_subset_of_ssubset hzt ht
  have hh := hs Z hzs (by obtain ⟨v,hv,_⟩ := hbz; exact ⟨v,hv⟩)
  refine ⟨Z,hzt,hzs,hbz,by omega,?_⟩
  intro U hu hbu
  by_contra! he
  exact (card_lt_card hu).not_ge (hmin U (mem_filter.mpr
    ⟨mem_powerset.mpr (hu.1.trans hzt),hbu,by omega⟩))

omit [Fintype V] [DecidableEq E] in
lemma cut_partition (a b : E → V) (hz : Z ⊆ S) (hu : U ⊆ Z) :
    (crosses a b S U).card + (crosses a b S (Z \ U)).card =
      2 * (crosses a b Z U).card + (crosses a b S Z).card := by
  simp only [crosses,card_filter,← sum_add_distrib]
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h₁ := @hz (a e)
  have h₂ := @hz (b e)
  have h₃ := @hu (a e)
  have h₄ := @hu (b e)
  simp only [mem_sdiff]
  grind

omit [Fintype V] [DecidableEq E] in
theorem Narrow.sturdy (hn : Narrow a b S Z) (hs : Sturdy a b S) : Sturdy a b Z := by
  intro U hu hne
  have ht : Z \ U ⊂ Z := by
    refine ⟨sdiff_subset,?_⟩
    obtain ⟨x,hx⟩ := hne
    exact fun h => (mem_sdiff.mp (h (hu.1 hx))).2 hx
  have ht' : (Z \ U).Nonempty := sdiff_nonempty.mpr hu.2
  have hx := hs _ (Finset.ssubset_of_ssubset_of_subset hu hn.sub.1) hne
  have hy := hs _ (Finset.ssubset_of_ssubset_of_subset ht hn.sub.1) ht'
  have he := cut_partition a b hn.sub.1 hu.1
  rw [hn.size] at he
  obtain ⟨v,hv,hb⟩ := hn.branch
  by_cases hm : v ∈ U
  · have := hn.minimal U hu ⟨v,hm,hb⟩
    omega
  have := hn.minimal _ ht ⟨v,mem_sdiff.mpr ⟨hv,hm⟩,hb⟩
  omega

end
end Gap.Accounts
