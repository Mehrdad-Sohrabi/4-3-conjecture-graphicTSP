import Poly.LPFlowMatrix

namespace Poly.Face
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : V)

theorem flow_coefficients (r : Rule V) :
    (∀ p, |(flowMatrix G s r).1 p| ≤ 2) ∧ |(flowMatrix G s r).2| ≤ 2 := by
  have hx (a b : V) (p : Cell V) : 0 ≤ weight a b p ∧ weight a b p ≤ 1 := by
    simp only [weight,coord]; split <;> omega
  have hf (d a b : V) (p : Cell V) : 0 ≤ arc d a b p ∧ arc d a b p ≤ 1 := by
    simp only [arc,coord]; split <;> omega
  have hb (d a : V) (p : Cell V) : 0 ≤ net d a p ∧ net d a p ≤ 1 := by
    rcases p with (_|⟨i,j,k⟩)
    · simp [net]
    simp only [net]; split <;> omega
  rcases r with (⟨⟨a,b⟩,k⟩|⟨⟨d,a,b⟩,k⟩|⟨⟨d,a⟩,k⟩)
  · fin_cases k <;> simp only [flowMatrix] <;> constructor
    all_goals
      first
      | intro p
        simp only [Pi.neg_apply,Pi.sub_apply,abs_le]
        have := hx a b p
        have := hx b a p
        omega
      | solve | norm_num
      | split_ifs <;> norm_num
  · fin_cases k <;> simp only [flowMatrix] <;> constructor
    all_goals
      first
      | intro p
        simp only [Pi.neg_apply,Pi.sub_apply,Pi.add_apply,abs_le]
        have := hx a b p
        have := hf d a b p
        have := hf d b a p
        omega
      | solve | norm_num
  · rw [flowMatrix]; split_ifs <;> constructor
    all_goals
      first
      | intro p
        simp only [Pi.neg_apply,Pi.zero_apply,abs_le]
        have := hb d a p
        omega
      | solve | norm_num

omit [DecidableEq V] in
theorem flow_objective_small (p : Cell V) : |flowObjective p| ≤ 1 := by
  cases p <;> simp [flowObjective]

end Poly.Face
