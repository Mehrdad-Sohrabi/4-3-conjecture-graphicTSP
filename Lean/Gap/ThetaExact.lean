import Gap.Theta

/-!
# Exact values on the theta family

For three internally disjoint paths of length k = n+2, the cut LP is 3k
and the minimum length of a tour is 4k−2. This also verifies equality in
the floor bound in Theorem 0.1 on this family.
-/

noncomputable section
open Finset
namespace Gap.Theta

variable {n : ℕ}

lemma fractional_branch (w : Fin (n+2) → ℝ)
    (hw : ∀ i j, i ≠ j → 2 ≤ w i + w j) : (n:ℝ) + 2 ≤ ∑ i, w i := by
  by_cases h : ∀ i, 1 ≤ w i
  · calc
      _ = ∑ _i : Fin (n+2), (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => h i)
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [← sum_erase_add _ _ (mem_univ i)]
  calc
    _ ≤ (∑ _j ∈ univ.erase i, (2 - w i)) + w i := by
      simp [card_erase_of_mem]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hi.le)]
    _ ≤ _ := by
      refine add_le_add_left ?_ _
      exact sum_le_sum fun j hj => sub_le_iff_le_add.mpr (hw j i (mem_erase.mp hj).1)

theorem cost_ge {x : V n → V n → ℝ} (hx : Feasible (graph n) x) :
    3 * ((n:ℝ) + 2) ≤ cost x := by
  rw [cost, sumDeg _ hx.supp hx.symm, add_self_div_two, Fintype.sum_prod_type]
  calc
    _ = ∑ _b : Fin 3, ((n:ℝ)+2) := by simp [mul_add]
    _ ≤ _ := by
      refine sum_le_sum fun b _ => fractional_branch _ ?_
      intro i j hij
      obtain ⟨S,hS,hU,hc⟩ := pair_cut x hx.supp hx.symm b i j hij
      rw [← hc]
      exact hx.cuts S hS hU

/-- The third branch omits its first edge and is otherwise doubled. -/
def copies (e : E n) : ℕ :=
  if e.1 = 0 then if e.2 = 0 then 0 else 2 else 1

def witness (n : ℕ) (u v : V n) : ℕ :=
  ∑ e : E n, if (u = a e ∧ v = z e) ∨ (u = z e ∧ v = a e) then copies e else 0

lemma witness_edge (e : E n) : witness n (a e) (z e) = copies e := by
  unfold witness
  rw [sum_eq_single_of_mem e (mem_univ _)]
  · simp
  · intro f _ h
    apply ite_eq_right
    rintro (⟨ha,hz⟩ | ⟨ha,hz⟩)
    · exact h (az_inj ha hz).symm
    · exact az_not_rev ha hz

lemma witness_symm (u v : V n) : witness n u v = witness n v u := by
  unfold witness
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> tauto

lemma witness_supp (u v : V n) (h : ¬ Adj u v) : witness n u v = 0 := by
  unfold witness
  refine sum_eq_zero fun e _ => ?_
  exact ite_eq_right (fun he => h ⟨e,he⟩)

lemma witness_conn (S : Finset (V n)) (hS : S.Nonempty) (hU : S ≠ univ) :
    0 < cut (witness n) S := by
  obtain ⟨e,he,hc⟩ := crosses_avoiding S hS hU (0,0)
  rw [cutEq _ witness_supp witness_symm]
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨e, mem_univ _, ?_⟩
  rw [ite_eq_left hc, witness_edge]
  unfold copies
  split_ifs <;> first | omega | exact (he (Prod.ext (by assumption) (by assumption))).elim

lemma witness_deg (v : V n) :
    deg (witness n) v = ∑ e : E n, ((if a e = v then copies e else 0) +
                                     (if z e = v then copies e else 0)) := by
  let g := fun u y => if u = v then witness n u y else 0
  have hs : ∀ u y, ¬ Adj u y → g u y = 0 := by
    intro u y h
    simp [g, witness_supp u y h]
  calc
    _ = ∑ u, ∑ y, g u y := by
      simp only [g, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true, deg]
    _ = _ := by
      rw [edgeSum g hs]
      refine sum_congr rfl fun e _ => ?_
      simp only [g, witness_symm (z e) (a e), witness_edge]

lemma pt_src (b : Fin 3) (i : ℕ) : pt (n:=n) b i = src ↔ i = 0 := by
  unfold pt
  split_ifs <;> simp_all [src,dst]

lemma pt_dst (b : Fin 3) (i : ℕ) : pt (n:=n) b i = dst ↔ n + 1 < i := by
  unfold pt
  split_ifs <;> simp_all [src,dst]

lemma pt_internal (b c : Fin 3) (i : ℕ) (j : Fin (n+1)) :
    pt (n:=n) b i = .inr (c,j) ↔ b = c ∧ i = j.val + 1 := by
  unfold pt
  split_ifs <;> simp only [src,dst, Sum.inr.injEq, Prod.mk.injEq, ← Fin.val_inj] <;> grind

lemma witness_even (v : V n) : Even (deg (witness n) v) := by
  rw [witness_deg, Fintype.sum_prod_type]
  rcases v with (_|_) | ⟨c,j⟩
  · change Even (∑ b : Fin 3, ∑ i : Fin (n+2),
      ((if a (b,i) = src then copies (b,i) else 0) +
       (if z (b,i) = src then copies (b,i) else 0)))
    have h (i : Fin (n+2)) : i.val = 0 ↔ i = 0 := Fin.val_eq_zero_iff
    simp only [a, z, pt_src, h, Nat.succ_ne_zero, ite_false, add_zero, sum_ite_eq',
      mem_univ, ite_true, Fin.sum_univ_three]
    norm_num [copies]
  · change Even (∑ b : Fin 3, ∑ i : Fin (n+2),
      ((if a (b,i) = dst then copies (b,i) else 0) +
       (if z (b,i) = dst then copies (b,i) else 0)))
    have h (i : Fin (n+2)) : n + 1 < i.val + 1 ↔ i = Fin.last (n+1) := by
      rw [← Fin.val_inj, Fin.val_last]
      omega
    have h' (i : Fin (n+2)) : ¬ n+1 < i.val := by omega
    have hl : Fin.last (n+1) ≠ 0 := by simp
    simp only [a, z, pt_dst, h, h', ite_false, zero_add, sum_ite_eq',
      mem_univ, ite_true, Fin.sum_univ_three]
    norm_num [copies, hl]
  · have ha (i : Fin (n+2)) : i.val = j.val + 1 ↔ i = j.succ := by rw [← Fin.val_inj, Fin.val_succ]
    have hz (i : Fin (n+2)) : i.val + 1 = j.val + 1 ↔ i = j.castSucc := by
      simp [← Fin.val_inj]
    simp only [a, z, pt_internal, ha, hz, ite_and, sum_add_distrib, sum_ite_irrel,
      sum_ite_eq', sum_const_zero, mem_univ, ite_true]
    by_cases hc : c = 0 <;> simp [copies, hc]; split_ifs <;> norm_num

theorem witness_tour (n : ℕ) : Tour (graph n) (witness n) :=
  ⟨witness_symm,witness_supp,witness_even,witness_conn⟩

theorem length_witness (n : ℕ) :
    length (witness n) = 4 * ((n:ℝ)+2) - 2 := by
  have hc : (∑ e : E n, copies e) = 4*n + 6 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [copies, Fin.sum_univ_succ, Fin.succ_ne_zero]
    norm_num
    omega
  rw [length, sumDeg _ witness_supp witness_symm, Nat.cast_add, add_self_div_two]
  simp only [witness_edge, hc]
  push_cast
  ring

/-- Both certificates attain the respective global minima. -/
theorem exact_values (n : ℕ) :
    Feasible (graph n) (unit n) ∧ Tour (graph n) (witness n) ∧
    cost (unit n) = 3 * ((n:ℝ)+2) ∧ length (witness n) = 4 * ((n:ℝ)+2) - 2 ∧
    (∀ x, Feasible (graph n) x → cost (unit n) ≤ cost x) ∧
    (∀ t, Tour (graph n) t → length (witness n) ≤ length t) := by
  refine ⟨unit_feasible n, witness_tour n, cost_unit n, length_witness n, ?_, ?_⟩
  · intro x hx
    rw [cost_unit]
    exact cost_ge hx
  · intro t ht
    rw [length_witness]
    exact length_ge ht

theorem floor_tight (n : ℕ) :
    length (witness n) = (⌊4 * (cost (unit n) - 1) / 3⌋ : ℤ) := by
  rw [cost_unit, length_witness]
  have hf : ⌊4 * (3 * ((n:ℝ)+2) - 1) / 3⌋ = 4 * (n:ℤ) + 6 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [hf]
  push_cast
  ring

end Gap.Theta
