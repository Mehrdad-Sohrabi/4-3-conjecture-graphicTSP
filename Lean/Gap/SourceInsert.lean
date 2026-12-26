import Gap.SourceIncidences

/-! Match the uniform pair at the three lost incidences to one of the
three open tours. No independence assumptions on any labels are used. -/
noncomputable section
namespace Gap.Source.Minimal
open Finset Slots Shore Blocks Replacement
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {p x : V} {S : Finset V}

theorem exactly (w : I → ℝ) (a : I → Fin 3 → ℕ) (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i = 1) (he : ∀ i, Even (∑ j, a i j))
    (hm : ∀ j, (∑ i, if Odd (a i j) then w i else 0) = 2/3) (i : I) :
    (Odd (a i 0) ∧ Odd (a i 1) ∧ ¬ Odd (a i 2)) ∨
    (Odd (a i 0) ∧ ¬ Odd (a i 1) ∧ Odd (a i 2)) ∨
    (¬ Odd (a i 0) ∧ Odd (a i 1) ∧ Odd (a i 2)) := by
  let g (i : I) := ∑ j, if Odd (a i j) then w i else 0
  have le (i : I) (_ : i ∈ univ) : g i ≤ 2 * w i := by
    have hh := he i
    rw [Fin.sum_univ_three,Nat.even_iff] at hh
    have := hw i
    unfold g
    rw [Fin.sum_univ_three]
    simp only [Nat.odd_iff]
    split_ifs <;> first | linarith | omega
  have hs : (∑ i, g i) = ∑ i, 2 * w i := by
    unfold g
    rw [sum_comm,← mul_sum,ht]
    simp [hm]
    norm_num
  have hi := (sum_eq_sum_iff_of_le le).mp hs i (mem_univ _)
  have hh := he i
  rw [Fin.sum_univ_three,Nat.even_iff] at hh
  unfold g at hi
  rw [Fin.sum_univ_three] at hi
  have := hw i
  simp only [Nat.odd_iff] at hi ⊢
  split_ifs at hi <;> first | omega | linarith

theorem select (w : I → ℝ) (a : I → Fin 3 → ℕ) (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i = 1) (he : ∀ i, Even (∑ j, a i j))
    (hm : ∀ j, (∑ i, if Odd (a i j) then w i else 0) = 2/3)
    (L₀ L₁ L₂ : ℝ) :
    (∑ i, w i * (3 * (if Odd (a i 0) then
      if Odd (a i 1) then L₂ else L₁ else L₀))) = L₀ + L₁ + L₂ := by
  have hh (j) : (∑ i, if Odd (a i j) then 0 else w i) = 1/3 := by
    have ha : (∑ i, if Odd (a i j) then 0 else w i) +
        (∑ i, if Odd (a i j) then w i else 0) = ∑ i, w i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split <;> simp
    linarith [hm j]
  have aux (L : ℝ) (j) :
      L = ∑ i, (if Odd (a i j) then 0 else w i) * (3 * L) := by
    rw [← sum_mul,hh];ring
  conv_rhs =>
    rw [aux L₀ 0,aux L₁ 1,aux L₂ 2,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases exactly w a hw ht he hm i with ⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩ <;>
    simp [h₀,h₁,h₂]

variable (h : Minimal G p x S)
include h

theorem insertion {w : I → ℝ} {D : I → Bool} {m : I → Outer S → Outer S → ℕ}
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i = 1)
    (hb : (∑ i, if D i then w i else 0) = 2/3)
    (hm : ∀ i, Pattern (graph G S) (proj S p) (proj S x) (D i) (m i))
    (ho : ∀ u v, (graph G S).Adj u v → (∑ i, if Odd (m i u v) then w i else 0) = 2/3) :
    ∃ n : I → ↥S → ↥S → ℕ, (∀ i, Physical (part G S) (n i)) ∧
      (∀ i j, Odd (deg (n i) j) ↔ Odd (load G S x (D i) (m i) j)) ∧
      ∑ i, w i * (3 * length (n i)) ≤ 4 * (Fintype.card ↥S : ℝ) - 6 := by
  obtain ⟨r,s,t,hr,hs,hu,hcost⟩ := h.strict
  let a := fun i k => load G S x (D i) (m i) (h.mark k)
  have he (i) : Even (∑ j, a i j) := h.total_load (hm i)
  have ha (j) : (∑ i, if Odd (a i j) then w i else 0) = 2/3 := h.marginal hb hm ho j
  let n := fun i => if Odd (a i 0) then if Odd (a i 1) then r else s else t
  have nr : Physical (part G S) r := ⟨hr.symm,hr.supp,hr.conn⟩
  have ns : Physical (part G S) s := ⟨hs.symm,hs.supp,hs.conn⟩
  have nt : Physical (part G S) t := ⟨hu.symm,hu.supp,hu.conn⟩
  refine ⟨n,fun i => by unfold n;split_ifs <;> assumption,?_,?_⟩
  · intro i j
    by_cases hj : j ∈ marks G p x S
    · obtain ⟨k,rfl⟩ := (h.mark_mem j).mp (mem_filter.mp hj).2
      change Odd (deg (n i) (h.mark k)) ↔ Odd (a i k)
      rcases exactly w a hw ht he ha i with ⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩ <;>
        fin_cases k <;> simp [n,h₀,h₁,h₂,hr.odd,hs.odd,hu.odd,h.mark_inj.eq_iff]
    have hn (k) : j ≠ h.mark k := fun hh => hj (hh.symm ▸ (h.enum k).property)
    rw [h.unmarked (hm i).toPhysical j hj]
    unfold n
    split_ifs <;> simp [hr.odd,hs.odd,hu.odd,hn]
  have hprice := select w a hw ht he ha (length t) (length s) (length r)
  have hlen (i) : length (n i) = if Odd (a i 0) then
      if Odd (a i 1) then length r else length s else length t := by
    unfold n
    split_ifs <;> rfl
  simp_rw [hlen]
  rw [hprice]
  linarith

end Gap.Source.Minimal
