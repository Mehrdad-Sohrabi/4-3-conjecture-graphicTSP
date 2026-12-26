import Gap.TerminalRound

/-!
# Section 8: the basic two-terminal inequality (*)

The dummy label has selection probability 2/3. A selected dummy label
produces the open state on the physical graph, and an unselected dummy
produces the closed state. Taking the best realization in each event
preserves their weighted average.
-/
noncomputable section
namespace Gap
open Finset Labelled Slots
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
variable {s t : V}

namespace Terminal

theorem best_states {I : Type} [Fintype I] (p : I → ℝ) (bit : I → Bool) (L : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1)
    (hm : (∑ i, if bit i then p i else 0) = 2/3) :
    ∃ c o : I, bit c = false ∧ bit o = true ∧
      L c + 2 * L o ≤ ∑ i, p i * (3 * L i) := by
  have hn₀ : (univ.filter (fun i => bit i = false)).Nonempty := by
    by_contra! h
    have hb (i : I) : bit i = true := by
      cases he : bit i
      · have hh : i ∈ univ.filter (fun i => bit i = false) := by simp [he]
        rw [h] at hh
        contradiction
      · rfl
    simp [hb,hs] at hm
    linarith
  have hn₁ : (univ.filter (fun i => bit i = true)).Nonempty := by
    by_contra! h
    have hb (i : I) : bit i = false := by
      cases he : bit i
      · rfl
      · have hh : i ∈ univ.filter (fun i => bit i = true) := by simp [he]
        rw [h] at hh
        contradiction
    norm_num [hb] at hm
  obtain ⟨c,hc,mc⟩ := exists_min_image _ L hn₀
  obtain ⟨o,ho,mo⟩ := exists_min_image _ L hn₁
  refine ⟨c, o, (mem_filter.mp hc).2, (mem_filter.mp ho).2, ?_⟩
  calc
    _ = (∑ i, p i) * (3 * L c) +
        (∑ i, if bit i then p i else 0) * (3 * (L o - L c)) := by rw [hs,hm]; ring
    _ ≤ _ := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      cases h : bit i
      · simp only [Bool.false_eq_true, ite_false, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mc i (mem_filter.mpr ⟨hi,h⟩)) (by norm_num)) (hp i)
      · simp only [ite_true, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ (hp i)
        linarith [mo i (mem_filter.mpr ⟨hi,h⟩)]

theorem basic (a b : E → V) (s t : V) (f : V → ℕ)
    (hst : s ≠ t) (hb : noBridge a b) (ha : ∀ e, G.Adj (a e) (b e))
    (hd : ∀ e, f (b e) < f (a e)) (hs : (inc a b s).card ≤ 2)
    (hc : ∀ v, v ≠ t → (inc a b v).card ≤ 3)
    (hdown : ∀ v, v ≠ t → ∃ e, a e = v)
    (hup : ∀ v, v ≠ s → v ≠ t → ∃ e, b e = v) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  have hl (e) : aug a t e ≠ aug b s e := by
    cases e with
    | none => exact hst.symm
    | some e => exact (ha e).ne
  obtain ⟨R,hpR,hcov⟩ := reserves a b s t (fun e => (ha e).ne) f hd hs hc hdown hup
  obtain ⟨I,inst,p,B,hp,hp1,hB,hm⟩ := parity (aug a t) (aug b s) hl
    (noBridge_add a b s t hb f hd hdown)
  let C (i : I) (e : E) := B i (some e)
  let m (i : I) := matrix a b (copies R (C i))
  have havg : ∑ i, p i * (3 * length (m i)) = ∑ e, price R e := by
    simp only [m, matrix_length, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => mean_price p C hp1 (fun d => hm (some d)) R e
  obtain ⟨c,o,hc',ho',hprice⟩ := best_states p (fun i => B i none) (fun i => length (m i))
    hp hp1 (hm none)
  exact ⟨m c, m o, (realize a b s t ha f hd R hcov (B c) (hB c)).1 hc',
    (realize a b s t ha f hd R hcov (B o) (hB o)).2 ho',
    hprice.trans (havg.le.trans hpR)⟩

end Terminal

/-- Basic two-terminal bound, allowing arbitrary degree at the sink. -/
theorem two_terminal_root (hG : TwoConnected G) (hst : s ≠ t) (hs : (neigh G s).card = 2)
    (hsub : ∀ i, i ≠ t → (neigh G i).card ≤ 3) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨E,inst,a,b,f,hb,ha,hd,hle,hc,hl,hu⟩ := Terminal.orient hG hst hs hsub
  exact Terminal.basic a b s t f hst hb ha hd ((hle s).trans hs.le) hc hl hu

/-- Section 8, first inequality in (*). The inequality for optimum
states follows by taking minima separately. -/
theorem two_terminal (hG : TwoConnected G) (hd : Subcubic G)
    (hst : s ≠ t) (hs : (neigh G s).card = 2) (_ht : (neigh G t).card = 2) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  exact two_terminal_root hG hst hs (fun i _ => hd i)

end Gap
