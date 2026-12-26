import Gap.TightCost

/-! # Uncrossing for the graphic cut LP and its active equations

The rectangle term of the directed cut identity vanishes for a pair
of crossing tight shores supported away from a common root. It then
vanishes for every direction supported on the fractional edges.
-/
noncomputable section
namespace Gap.Tight
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x d : V → V → ℝ} {A B : Finset V} {r : V}

def diagonal (A B : Finset V) (i j : V) : Prop :=
  (i ∈ A ∧ i ∉ B ∧ j ∈ B ∧ j ∉ A) ∨ (i ∈ B ∧ i ∉ A ∧ j ∈ A ∧ j ∉ B)

def diff (x : V → V → ℝ) (A B : Finset V) :=
  ∑ i, ∑ j, if diagonal A B i j then x i j else 0

theorem expanded (x : V → V → ℝ) (A : Finset V) :
    cut x A = ∑ i, ∑ j, if i ∈ A ∧ j ∉ A then x i j else 0 := by
  have hA : A = univ.filter (fun i => i ∈ A) := by simp
  have hc : Aᶜ = univ.filter (fun i => i ∉ A) := by ext; simp
  rw [cut,hc]
  conv_lhs => arg 1; rw [hA]
  simp only [sum_filter,ite_and]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [h]

theorem identity (x : V → V → ℝ) (A B : Finset V) :
    cut x A + cut x B = cut x (A ∩ B) + cut x (A ∪ B) + diff x A B := by
  simp only [expanded,diff,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h₁ : i ∈ A <;> by_cases h₂ : i ∈ B <;> by_cases h₃ : j ∈ A <;>
    by_cases h₄ : j ∈ B <;> simp [diagonal,h₁,h₂,h₃,h₄]

theorem diff_zero (hx : Feasible G x) (hd : Direction x d) (hz : diff x A B = 0) :
    diff d A B = 0 := by
  have h0 (i j) : 0 ≤ if diagonal A B i j then x i j else 0 := by
    split <;> first | exact hx.nonneg _ _ | exact le_rfl
  have hz' := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg (fun j _ => h0 i j))).mp hz
  apply sum_eq_zero
  intro i hi
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => h0 i j)).mp (hz' i hi)
  apply sum_eq_zero
  intro j hj
  split
  · rename_i he
    apply hd.2
    have hy := h j hj
    rw [ite_eq_left he] at hy
    simp [Frac,hy]
  · rfl

def Cross (A B : Finset V) : Prop :=
  (A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

theorem uncross (hx : Feasible G x) (hd : Direction x d)
    (ha : r ∉ A) (hb : r ∉ B) (hA : cut x A = 2) (hB : cut x B = 2)
    (hc : Cross A B) :
    cut x (A ∩ B) = 2 ∧ cut x (A ∪ B) = 2 ∧
    cut d A + cut d B = cut d (A ∩ B) + cut d (A ∪ B) := by
  have hi := hx.cuts (A ∩ B) hc.1 (fun h => ha (mem_inter.mp (show r ∈ A ∩ B by rw [h];simp)).1)
  have hu := hx.cuts (A ∪ B) (hc.1.mono (inter_subset_left.trans subset_union_left))
    (fun h => (show r ∉ A ∪ B by simp [ha,hb]) (by rw [h];simp))
  have hp : 0 ≤ diff x A B := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split <;> first | exact hx.nonneg _ _ | exact le_rfl
  have he := identity x A B
  refine ⟨by linarith,by linarith,?_⟩
  rw [identity,diff_zero hx hd (show diff x A B = 0 by linarith),add_zero]

theorem complement (hs : ∀ i j, x i j = x j i) (S : Finset V) : cut x Sᶜ = cut x S := by
  rw [cut,compl_compl,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hs j i

end Gap.Tight
