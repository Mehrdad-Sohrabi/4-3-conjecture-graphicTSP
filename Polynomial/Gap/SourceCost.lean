import Gap.SourcePortal

/-! State selection for any simultaneous parity distribution. The
zero-weight outcomes may violate saturation. They are still assigned
valid local matrices. -/
noncomputable section
namespace Gap.Source.Triple
open Finset Slots Labelled Accounts Missing
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {G : SimpleGraph V} {a b : E → V} {S : Finset V} {i j : E}
    {K : SimpleGraph ↥S} {T : Fin 3 → ↥S} {B : E → Bool}

theorem weight (w : I → ℝ) (A : I → Fin 3 → ℕ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (he : ∀ i, Even (∑ j, A i j))
    (hm : ∀ j, (∑ i, if Odd (A i j) then w i else 0) = 2/3)
    (L : Fin 3 → ℝ) (N : I → ℝ)
    (hi : ∀ i k, (∀ j, Odd (A i j) ↔ j ≠ k) → N i = L k) :
    ∑ i, w i * (3 * N i) = ∑ k, L k := by
  let g (i : I) (j : Fin 3) := if Odd (A i j) then 0 else w i
  have hsum (j) : ∑ i, g i j = 1/3 := by
    have ha : (∑ i, g i j) + (∑ i, if Odd (A i j) then w i else 0) = ∑ i, w i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold g; split <;> simp
    linarith [hm j]
  have hl (i) (h : i ∈ univ) : w i ≤ ∑ j, g i j := by
    have := hw i
    have hh := he i
    rw [Fin.sum_univ_three,Nat.even_iff] at hh
    unfold g
    rw [Fin.sum_univ_three]
    simp only [Nat.odd_iff]
    split_ifs <;> first | linarith | omega
  have hgs : ∑ i, w i = ∑ i, ∑ j, g i j := by
    rw [sum_comm,ht]; simp [hsum]
  have aux (k) : L k = ∑ i, g i k * (3 * L k) := by
    rw [← sum_mul,hsum]; ring
  conv_rhs =>
    enter [2,k]
    rw [aux k]
  rw [sum_comm (f:=fun k i => g i k * (3 * L k))]
  apply sum_congr rfl
  intro i h
  by_cases hz : w i = 0
  · simp [hz,g]
  have hs := (sum_eq_sum_iff_of_le hl).mp hgs i h
  have hh := he i
  rw [Fin.sum_univ_three,Nat.even_iff] at hh
  have alt : ∃ k, ∀ j, Odd (A i j) ↔ j ≠ k := by
    have hv : ¬ (¬ Odd (A i 0) ∧ ¬ Odd (A i 1) ∧ ¬ Odd (A i 2)) := by
      rintro ⟨h₀,h₁,h₂⟩
      rw [Fin.sum_univ_three] at hs
      simp [g,h₀,h₁,h₂] at hs
      exact hz (by linarith)
    simp only [Nat.odd_iff] at hv ⊢
    by_cases h₀ : A i 0 % 2 = 1
    · by_cases h₁ : A i 1 % 2 = 1
      · exact ⟨2,fun j => by fin_cases j <;> simp <;> omega⟩
      exact ⟨1,fun j => by fin_cases j <;> simp <;> omega⟩
    exact ⟨0,fun j => by fin_cases j <;> simp <;> omega⟩
  obtain ⟨k,hk⟩ := alt
  simp [hi _ _ hk,g,hk]

theorem append_zero (hg : ∀ e, G.Adj (a e) (b e))
    {rank : V → ℕ} (ho : Descends a b S rank) (hh : ∀ u v, K.Adj u v → G.Adj u.val v.val)
    (hb : Shore.ConnectedOn K univ 2) (hout : outgoing a b S = {i,j}) (hne : i ≠ j)
    {r s : Bool} (hr : r = true ∨ s = true)
    (he : ∀ v : ↥S, Even (marks a b S B v.val)) :
    ∃ M, Local G a b S ∅ rank B (append a b S (reserve i r s) B M) := by
  let m := Shore.m K
  refine ⟨m + m,append_local hg ho ?_ ?_ ?_ ?_ ?_⟩
  · rcases hr with hr|hr
    · exact ⟨i,by rw [hout];simp,by simp [reserve,hr]⟩
    exact ⟨j,by rw [hout];simp,by simp [reserve,hr,hne.symm]⟩
  · intro u v; simp [m,Shore.m,K.adj_comm u v]
  · intro u v hu; simp [m,Shore.m,mt (hh u v) hu]
  · intro v
    exact Even.add (by simp [deg,sum_add_distrib]) (he v)
  intro A hn hu
  obtain ⟨v,hv⟩ := hn
  obtain ⟨u,hU⟩ : ∃ u, u ∉ A := by by_contra! h;exact hu (eq_univ_of_forall h)
  have ha : 2 ≤ cut m A := hb A v (mem_univ _) hv u (mem_univ _) hU
  have he : cut (m+m) A = cut m A + cut m A := by simp [cut,sum_add_distrib]
  rw [he]
  omega

end Gap.Source.Triple
