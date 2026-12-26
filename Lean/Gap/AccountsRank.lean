import Gap.AccountsRefine
import Gap.AccountsOrder

/-! # Lexicographic ranks for recursive applications of the order rule -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {K : Type} [Fintype K] [DecidableEq K] {cell root : K → Finset V}
  {owner : V → K} {f : K → ℕ} {A D : E → V} {cost : ℝ}

def refineRank (S : Finset V) (rank : V → ℕ) (owner : V → K) (f : K → ℕ) (v : V) :=
  rank v * (univ.sup f + 1) + if v ∈ S then f (owner v) else univ.sup f

omit [Fintype V] [DecidableEq K] in
theorem rank_strict {v w : V} (h : rank v < rank w) :
    refineRank S rank owner f v < refineRank S rank owner f w := by
  have hb : f (owner v) ≤ univ.sup f := le_sup (mem_univ _)
  have he := Nat.mul_le_mul_right (univ.sup f + 1) (show rank v + 1 ≤ rank w from h)
  rw [add_mul,one_mul] at he
  unfold refineRank
  split_ifs <;> omega

omit [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq K] in
theorem finer (hc : ∀ v k, v ∈ cell k ↔ v ∈ S ∧ owner v = k)
    (hs : ∀ v ∈ S, ∀ w ∈ S, rank v = rank w)
    (ho : Descends A D S rank)
    (hf : ∀ e, A e ∈ S → D e ∈ S → owner (A e) ≠ owner (D e) →
      f (owner (D e)) < f (owner (A e))) (k : K) :
    Descends A D (cell k) (refineRank S rank owner f) := by
  intro e ha hd
  obtain ⟨ha,he⟩ := (hc _ _).mp ha
  by_cases hh : D e ∈ S
  · have hn : owner (A e) ≠ owner (D e) := fun h => hd ((hc _ _).mpr ⟨hh,h.symm.trans he⟩)
    simp only [refineRank,ite_eq_left hh,ite_eq_left ha,hs _ ha _ hh]
    exact Nat.add_lt_add_left (hf e ha hh hn) _
  exact rank_strict (ho e ha hh)

theorem refine_rule (hc : ∀ v k, v ∈ cell k ↔ v ∈ S ∧ owner v = k)
    (hs : ∀ v ∈ S, ∀ w ∈ S, rank v = rank w)
    (hr : ∀ k, root k ⊆ R) (hflip : Flip a b A D S)
    (price : K → ℝ)
    (h : ∀ k, GateCan G A D (cell k) (root k) (refineRank S rank owner f) (price k)) :
    GateCan G a b S R rank (∑ k, price k) := by
  apply GateCan.reorient hflip
  apply regroup hc hr _ _ price h
  · intro k v hv w hw
    obtain ⟨hv,hv'⟩ := (hc _ _).mp hv
    obtain ⟨hw,hw'⟩ := (hc _ _).mp hw
    simp only [refineRank,ite_eq_left hv,ite_eq_left hw,hs v hv w hw,hv',hw']
  intro v hv w hw hlt
  rw [refineRank,refineRank,ite_eq_right hw,ite_eq_left hv] at hlt
  by_contra! he
  exact hlt.not_ge (Nat.add_le_add (Nat.mul_le_mul_right _ he) (le_sup (mem_univ _)))

end
end Gap.Accounts
