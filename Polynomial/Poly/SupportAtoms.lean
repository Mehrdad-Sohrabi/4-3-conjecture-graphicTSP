import Poly.SupportTight

/-! # Reading a symmetric LP matrix on an enumeration of its support -/

namespace Poly.Support
open Gap Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {x : V → V → ℝ} {a b : E → V}

structure Enumerates (x : V → V → ℝ) (a b : E → V) : Prop where
  positive : ∀ e, 0 < x (a e) (b e)
  unique : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f
  covers : ∀ i j, 0 < x i j → ∃ e, (a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)

namespace Enumerates

omit [Fintype E] in
theorem adj (h : Enumerates x a b) (hx : Feasible G x) (e : E) : G.Adj (a e) (b e) :=
  by_contra fun hn => (h.positive e).ne' (hx.supp _ _ hn)

theorem matrix (h : Enumerates x a b) (hx : Feasible G x) (i j : V) :
    x i j = ∑ e, x (a e) (b e) * atom (a e) (b e) i j := by
  have hz (e : E) (hn : ¬ ((a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i))) :
      x (a e) (b e) * atom (a e) (b e) i j = 0 := by
    unfold atom point
    split_ifs <;> simp <;> grind
  rcases (hx.nonneg i j).eq_or_lt with he|hp
  · rw [← he]
    symm
    refine sum_eq_zero fun e _ => hz e ?_
    have hp := h.positive e
    have hs := hx.symm i j
    grind
  obtain ⟨e,he⟩ := h.covers i j hp
  rw [sum_eq_single_of_mem e (mem_univ _)]
  · have hn := (h.adj hx e).ne
    rcases he with ⟨he,he'⟩|⟨he,he'⟩ <;> subst i <;> subst j
    · simp [atom,point,hn]
    simp [atom,point,hn.symm,hx.symm (b e) (a e)]
  intro f _ hf
  exact hz f (fun hh => hf (h.unique f e (by grind)))

theorem cut_eq (h : Enumerates x a b) (hx : Feasible G x) (S : Finset V) :
    cut x S = ∑ e, x (a e) (b e) * cut (atom (a e) (b e)) S := by
  unfold cut
  calc
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, ∑ e, x (a e) (b e) * atom (a e) (b e) i j :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.matrix hx i j
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm (s:=univ)]
      refine sum_congr rfl ?_
      intro i _
      rw [sum_comm]

theorem total (h : Enumerates x a b) (hx : Feasible G x) :
    ∑ e, x (a e) (b e) = cost x := by
  have hh (e : E) : ∑ i, ∑ j, atom (a e) (b e) i j = 2 := by
    have he := cost_atom (a e) (b e)
    unfold cost deg at he
    linarith
  have ht : ∑ i, deg x i = ∑ e, x (a e) (b e) * 2 := by
    calc
      _ = ∑ i, ∑ j, ∑ e, x (a e) (b e) * atom (a e) (b e) i j :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.matrix hx i j
      _ = ∑ e, x (a e) (b e) * ∑ i, ∑ j, atom (a e) (b e) i j := by
        simp only [mul_sum]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp only [hh]
  rw [cost,ht,← sum_mul]
  ring

end Enumerates
end Poly.Support
