import Poly.OuterDirectCore

/-! # Combining all local costs and all edge parities on the same rows -/

namespace Poly.Outer.Direct
open Finset Gap Gap.Assembly Gap.Accounts
variable {V E K I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype K]
    [DecidableEq K] [Fintype I] {G : SimpleGraph V} {a b : E → V}
    {cell roots : K → Finset V} {owner : V → K} {base : V} {rank : V → ℕ}
    {p : I → ℝ} {B : I → E → Bool} {price : K → ℝ} {P : V → Finset E}

omit [DecidableEq K] in
theorem total_reflects (hc : ∀ v k, v ∈ cell k ↔ owner v = k)
    {C : E → Bool} {M : K → Piece V}
    (h : ∀ k, Reflects a b (cell k) C (M k)) : Reflects a b univ C (total M) := by
  classical
  intro i j
  have hh : ∑ k, charged a b (cell k) C i j = charged a b univ C i j := by
    simp only [charged,card_filter,hc]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro e _
    by_cases he : C e = true ∧ ((a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)) <;> simp [he]
  have hp := even_sum (s:=univ) _ (fun k _ => h k i j)
  rw [sum_add_distrib,hh] at hp
  exact hp

theorem simultaneous (hc : ∀ v k, v ∈ cell k ↔ owner v = k)
    (hr : ∀ k, roots k ⊆ {base})
    (ho : ∀ k, ∀ v ∈ cell k, ∀ w ∈ cell k, rank v = rank w)
    (hl : Law a b p B) (he : ∀ k, Equipped P (cell k) p B)
    (h : ∀ k, Rule G a b (cell k) (roots k) rank (price k) P) :
    ∃ t : I → Piece V, (∀ i, Tour G (t i)) ∧ (∀ i, Reflects a b univ (B i) (t i)) ∧
      (∑ i, p i * (3 * length (t i))) ≤ ∑ k, price k := by
  choose m hlocal hpar hcost using fun k => h k p B (hl.restrict _) (he k)
  let M (i : I) (k : K) := m k i
  refine ⟨fun i => total (M i),fun i => Accounts.combine hc hr ho (hl.even i)
    (M i) (fun k => hlocal k i),fun i => total_reflects hc (fun k => hpar k i),?_⟩
  simp only [sum_length,mul_sum]
  rw [sum_comm]
  exact sum_le_sum (fun k _ => hcost k)

end Poly.Outer.Direct
