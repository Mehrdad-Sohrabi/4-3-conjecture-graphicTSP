import Gap.Ratio

/-! # Every positive coordinate of every optimum meets a tight cut

If all cuts separating its endpoints had slack, reducing that one
undirected coordinate by the smaller of its value and the minimum
slack would give a cheaper feasible point. The proof needs neither
extremality nor a nondegeneracy hypothesis.
-/
namespace Poly.Support
open Gap Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : V → V → ℝ} {i j : V}

def point (i j a b : V) : ℝ := if a = i then if b = j then 1 else 0 else 0

def atom (i j a b : V) := point i j a b + point j i a b

theorem cut_point (i j : V) (A : Finset V) :
    cut (point i j) A = if i ∈ A ∧ j ∉ A then 1 else 0 := by
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [cut,point,hi,hj]

theorem cut_atom (i j : V) (A : Finset V) :
    cut (atom i j) A = if i ∈ A ↔ j ∈ A then 0 else 1 := by
  have h : cut (atom i j) A = cut (point i j) A + cut (point j i) A := by
    simp [cut,atom,sum_add_distrib]
  rw [h,cut_point,cut_point]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi,hj]

theorem cost_atom (i j : V) : cost (atom i j) = 1 := by
  unfold cost deg atom
  rw [sum_congr rfl (fun _ _ => sum_add_distrib),sum_add_distrib]
  norm_num [point,← ite_sum_zero]

omit [DecidableEq V] in
theorem separating {A : Finset V} (h : ¬(i ∈ A ↔ j ∈ A)) : A.Nonempty ∧ A ≠ univ := by
  refine ⟨?_,fun he => h (by simp [he])⟩
  by_contra hh
  rw [not_nonempty_iff_eq_empty] at hh
  exact h (by simp [hh])

theorem tight_at (hx : Feasible G x) (ho : cost x = LP G) (hp : 0 < x i j) :
    ∃ S : Finset V, ¬(i ∈ S ↔ j ∈ S) ∧ cut x S = 2 := by
  have hij : G.Adj i j := by_contra fun h => hp.ne' (hx.supp _ _ h)
  let T := univ.filter fun A : Finset V => ¬(i ∈ A ↔ j ∈ A)
  have ht : {i} ∈ T := by simp [T,hij.ne.symm]
  obtain ⟨A,ha,hm⟩ := exists_min_image T (cut x) ⟨_,ht⟩
  have he := (mem_filter.mp ha).2
  refine ⟨A,he,?_⟩
  have hl := hx.cuts A (separating he).1 (separating he).2
  by_contra hne
  let r := min (x i j) (cut x A - 2)
  have hr : 0 < r := lt_min hp (sub_pos.mpr (lt_of_le_of_ne hl (Ne.symm hne)))
  let y := fun a b => x a b - r * atom i j a b
  have hy : Feasible G y := by
    constructor
    · intro a b
      simp only [y,atom,point,hx.symm a b]
      split_ifs <;> grind
    · intro a b
      have h := min_le_left (x i j) (cut x A - 2)
      have hn := hij.ne
      have hs := hx.symm i j
      have hh := hx.nonneg a b
      unfold y atom point r
      split_ifs <;> simp <;> grind
    · intro a b hn
      have hf := hij.symm
      unfold y
      rw [hx.supp _ _ hn]
      unfold atom point
      split_ifs <;> simp <;> grind
    intro S hs ht'
    have hh : cut y S = cut x S - r * cut (atom i j) S := by
      simp [cut,y,mul_sum,sum_sub_distrib]
    rw [hh,cut_atom]
    split
    · simpa using hx.cuts S hs ht'
    rename_i hcut
    have hh' := hm S (mem_filter.mpr ⟨mem_univ _,hcut⟩)
    have hle : r ≤ cut x A - 2 := min_le_right _ _
    linarith
  have hcost : cost y = cost x - r * cost (atom i j) := by
    simp only [cost,deg,y,sum_sub_distrib,← mul_sum]
    ring
  rw [cost_atom,ho] at hcost
  linarith [hy.LP_le]

end Poly.Support
