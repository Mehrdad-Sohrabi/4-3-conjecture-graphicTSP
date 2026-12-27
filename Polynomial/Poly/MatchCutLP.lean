import Poly.MatchThreshold

/-! # Pair-cut solver from one bounded linear optimization -/
namespace Poly.Matching.Linear
open Finset Cuts
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {a b : E → V} {s t : V} {z : Point E}
variable [DecidableEq E]

omit [Fintype E] [Fintype V] [DecidableEq E] in
theorem bit_ok (a b : E → V) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    Potential a b s t (bit S) := by
  refine ⟨?_,by simp [bit,hs],by simp [bit,ht]⟩
  intro v
  unfold bit
  split <;> norm_num

def solveCut (solve : Solver (Rows E) (Cols V E)) : MinCut V E :=
  fun a b z s t => support fun v => solve (matrix a b z s t) (.inl v)

theorem solveCut_ok {solve : Solver (Rows E) (Cols V E)} (h : Exact solve) :
    MinCutOK (solveCut solve) := by
  intro a b z hp s t hne
  let p := fun v => solve (matrix a b z s t) (.inl v)
  let h₀ := bit_ok a b (mem_singleton_self s) (show t ∉ ({s}:Finset V) by simp [hne.symm])
  obtain ⟨hy,hy'⟩ := h (matrix a b z s t) ⟨_,lift_ok h₀ z⟩
  obtain ⟨hp',hle⟩ := project hy hp
  have hmin (q) (hq : Potential a b s t q) : energy a b z p ≤ energy a b z q := by
    refine hle.trans ((hy' _ (lift_ok hq z)).trans ?_)
    rw [obj_eq]
    exact le_rfl
  have he := energy_le hp' hmin
  refine ⟨.inl ⟨?_,?_⟩,?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,by dsimp only; rw [hp'.src]; norm_num⟩
  · intro ht
    exact (show ¬ 0 < solve (matrix a b z s t) (.inl t) by rw [hp'.dst]; simp)
      (mem_filter.mp ht).2
  intro S hS
  rcases hS with ⟨hs,ht⟩|⟨ht,hs⟩
  · exact he.trans ((hmin _ (bit_ok a b hs ht)).trans_eq (bit_weight _ _ _ _))
  have hc := bit_ok a b (s:=s) (t:=t) (S:=Sᶜ) (by simp [hs]) (by simp [ht])
  exact he.trans ((hmin _ hc).trans_eq ((bit_weight _ _ _ _).trans (weight_compl _ _ _ _)))

omit [DecidableEq E] in
theorem rows_count : Fintype.card (Rows E) = 2 + 2 * Fintype.card E := by
  simp [Rows,mul_comm]

omit [DecidableEq V] [DecidableEq E] in
theorem cols_count : Fintype.card (Cols V E) = Fintype.card V + Fintype.card E := by
  simp [Cols]

end Poly.Matching.Linear
