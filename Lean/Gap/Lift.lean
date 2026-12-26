import Gap.Parity

/-! # Reading a physical tour from labelled edges
Parallel labelled edges are counted separately. A descending used exit
at every vertex except the root proves all cut constraints.
-/
open Finset
noncomputable section
namespace Gap.Labelled

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : SimpleGraph V} (a b : E → V) (m : E → ℕ)

def matrix (i j : V) : ℕ :=
  ∑ e, ((if j = b e then if i = a e then m e else 0 else 0) +
        (if j = a e then if i = b e then m e else 0 else 0))

omit [Fintype V] in
theorem matrix_symm (i j : V) : matrix a b m i j = matrix a b m j i := by
  apply sum_congr rfl
  intro e _
  split_ifs <;> omega

theorem matrix_degree (hl : ∀ e, a e ≠ b e) (i : V) :
    deg (matrix a b m) i = ∑ e ∈ inc a b i, m e := by
  unfold deg matrix inc
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  have := hl e
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  split_ifs <;> grind

theorem matrix_length : length (matrix a b m) = ∑ e, (m e : ℝ) := by
  have h (i : V) : deg (matrix a b m) i =
      ∑ e, ((if i = a e then m e else 0) + (if i = b e then m e else 0)) := by
    unfold deg matrix
    rw [sum_comm]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  unfold length
  simp_rw [h]
  rw [sum_comm]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, Nat.cast_add,
    add_self_div_two, Nat.cast_sum]

omit [Fintype V] in
theorem matrix_uses (e : E) (he : 0 < m e) : 0 < matrix a b m (a e) (b e) := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨e, mem_univ _, by simp [he]⟩

theorem matrix_tour (ha : ∀ e, G.Adj (a e) (b e))
    (heven : ∀ v, Even (∑ e ∈ inc a b v, m e))
    (t : V) (f : V → ℕ) (hd : ∀ e, f (b e) < f (a e))
    (hexit : ∀ v, v ≠ t → ∃ e, a e = v ∧ 0 < m e) :
    Tour G (matrix a b m) := by
  have escape (S : Finset V) (hs : S.Nonempty) (ht : t ∉ S) :
      ∃ e, a e ∈ S ∧ b e ∉ S ∧ 0 < m e := by
    obtain ⟨v,hv,hmin⟩ := exists_min_image S f hs
    obtain ⟨e,rfl,he⟩ := hexit v (ne_of_mem_of_not_mem hv ht)
    exact ⟨e,hv,fun h => (hd e).not_ge (hmin _ h),he⟩
  refine ⟨matrix_symm a b m, ?_, ?_, ?_⟩
  · intro i j hij
    apply sum_eq_zero
    intro e _
    have h1 := ha e
    have h2 := h1.symm
    split_ifs <;> grind
  · intro v
    rw [matrix_degree a b m (fun e => (ha e).ne)]
    exact heven v
  · intro S hs hS
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    by_cases h : t ∈ S
    · obtain ⟨e,h1,h2,h3⟩ := escape Sᶜ (by rw [← ne_empty_iff_nonempty]; simpa using hS) (by simpa using h)
      refine ⟨b e, by simpa using h2, sum_pos' (fun _ _ => Nat.zero_le _) ⟨a e,h1,?_⟩⟩
      rw [matrix_symm]
      exact matrix_uses a b m e h3
    · obtain ⟨e,h1,h2,h3⟩ := escape S hs h
      exact ⟨a e,h1,sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨b e,mem_compl.mpr h2,matrix_uses a b m e h3⟩⟩

end Gap.Labelled
