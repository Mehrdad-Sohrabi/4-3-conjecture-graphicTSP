import Gap.Common

namespace Gap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- After deleting any single vertex every nontrivial cut has an edge. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  ∀ (r : V) (S : Finset V), r ∉ S → S.Nonempty → (∃ b ∉ S, b ≠ r) →
    ∃ a ∈ S, ∃ b ∉ S, b ≠ r ∧ G.Adj a b

variable {G : SimpleGraph V}

/-- The remaining case of the proposed bound after block reduction and capping. -/
def BlockBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V → V → ℝ),
    4 ≤ Fintype.card V → TwoConnected G → Feasible G x → Capped x →
      ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (cost x - 1)

theorem third_vertex (hn : 3 ≤ Fintype.card V) {i j : V} (h : i ≠ j) :
    ∃ k : V, k ≠ i ∧ k ≠ j := by
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i, j}) (t := univ) (by rw [card_pair h, card_univ]; omega)
  exact ⟨k, by simpa using hk⟩

theorem TwoConnected.bridgeless (hG : TwoConnected G) (hn : 3 ≤ Fintype.card V) :
    Bridgeless G := by
  intro S u v hu hv huv
  obtain ⟨k, hku, hkv⟩ := third_vertex hn huv.ne
  by_cases hk : k ∈ S
  · obtain ⟨a, ha, b, hb, hbu, hab⟩ := hG u (S.erase u) (notMem_erase _ _)
      ⟨k, mem_erase.mpr ⟨hku, hk⟩⟩ ⟨v, by simp [hv], huv.ne.symm⟩
    exact ⟨a, (mem_erase.mp ha).2, b, fun h => hb (mem_erase.mpr ⟨hbu, h⟩),
      hab, Or.inl (mem_erase.mp ha).1⟩
  · obtain ⟨a, ha, b, hb, hbv, hab⟩ := hG v S hv ⟨u, hu⟩ ⟨k, hk, hkv⟩
    exact ⟨a, ha, b, hb, hab, Or.inr hbv⟩

end Gap
