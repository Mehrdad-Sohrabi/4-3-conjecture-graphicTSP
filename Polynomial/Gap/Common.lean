import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! The graphic cut relaxation. Matrices are symmetric, so summing rows counts
each edge twice. In a cut we sum from the shore to its complement only. -/
noncomputable section
namespace Gap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def deg {R : Type} [AddCommMonoid R] (x : V → V → R) (i : V) : R :=
  ∑ j, x i j

def cut {R : Type} [AddCommMonoid R] (x : V → V → R) (S : Finset V) : R :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j

def cost (x : V → V → ℝ) : ℝ := (∑ i, deg x i) / 2

def length (t : V → V → ℕ) : ℝ := ((∑ i, deg t i : ℕ) : ℝ) / 2

structure Feasible (G : SimpleGraph V) (x : V → V → ℝ) : Prop where
  symm : ∀ i j, x i j = x j i
  nonneg : ∀ i j, 0 ≤ x i j
  supp : ∀ i j, ¬ G.Adj i j → x i j = 0
  cuts : ∀ S : Finset V, S.Nonempty → S ≠ univ → 2 ≤ cut x S

structure Tour (G : SimpleGraph V) (t : V → V → ℕ) : Prop where
  symm : ∀ i j, t i j = t j i
  supp : ∀ i j, ¬ G.Adj i j → t i j = 0
  even : ∀ i, Even (deg t i)
  conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut t S

def Capped (x : V → V → ℝ) : Prop := ∀ i j, x i j ≤ 1

def Bridgeless (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (i j : V), i ∈ S → j ∉ S → G.Adj i j →
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ (a ≠ i ∨ b ≠ j)

def IsBound (r : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V → V → ℝ),
    4 ≤ Fintype.card V → Feasible G x → ∃ t, Tour G t ∧ length t ≤ r * cost x

theorem Feasible.two_le_deg {G : SimpleGraph V} {x : V → V → ℝ}
    (hx : Feasible G x) (hn : 2 ≤ Fintype.card V) (i : V) : 2 ≤ deg x i := by
  have hi : ({i} : Finset V) ≠ univ := by
    intro h
    have := congrArg Finset.card h
    simp at this
    omega
  have h := hx.cuts _ (singleton_nonempty i) hi
  rw [cut, sum_singleton, compl_eq_univ_sdiff, sdiff_singleton_eq_erase] at h
  rw [deg, ← sum_erase_add _ _ (mem_univ i), hx.supp i i (by simp), add_zero]
  exact h

theorem Feasible.card_le {G : SimpleGraph V} {x : V → V → ℝ}
    (hx : Feasible G x) (hn : 2 ≤ Fintype.card V) : (Fintype.card V : ℝ) ≤ cost x := by
  have h : (∑ _ : V, (2 : ℝ)) ≤ ∑ i, deg x i :=
    Finset.sum_le_sum fun i _ => hx.two_le_deg hn i
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  unfold cost
  linarith

end Gap
