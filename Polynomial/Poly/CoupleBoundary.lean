import Poly.CoupleMean

/-! Boundary laws used at a disjoint union, a two-cut and a three-cut.
The state at a three-cut records its single omitted edge. -/

namespace Poly.Coupling
variable {α β σ : Type} [DecidableEq σ] {p : Law α} {q : Law β}

theorem Law.decompose [Fintype σ] (p : Law α) (state : α → σ) (f : σ → ℚ) :
    p.mean (fun x => f (state x)) = ∑ s, p.prob state s * f s := by
  rw [Law.mean,weighted_finite _ state f Finset.univ (by simp),Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [Law.prob,div_mul_eq_mul_div]

theorem Law.boolean (p : Law α) (state : α → Bool) (f : Bool → ℚ) :
    p.mean (fun x => f (state x)) =
      p.prob state false * f false + p.prob state true * f true := by
  rw [p.decompose]
  simp [add_comm]

theorem Valid.false_prob (hp : Valid p) (state : α → Bool) :
    p.prob state false = 1 - p.prob state true := by
  have := p.boolean state (fun _ => 1)
  rw [hp.mean_const] at this
  linarith

theorem disjoint_law (hp : Valid p) (hq : Valid q) :
    Certificate (fun _ => ()) (fun _ => ()) p q := by
  refine correct hp hq ((same_iff_prob hp hq).mpr ?_)
  intro s
  cases s
  simp only [Law.prob_mean,ite_true,hp.mean_const,hq.mean_const]

theorem two_cut_law {left : α → Bool} {right : β → Bool}
    (hp : Valid p) (hq : Valid q) (hl : p.prob left true = q.prob right true) :
    Certificate left right p q := by
  refine correct hp hq ((same_iff_prob hp hq).mpr ?_)
  intro s
  cases s
  · rw [hp.false_prob,hq.false_prob,hl]
  exact hl

def spoke (omitEdge : α → Fin 3) (i : Fin 3) (x : α) : Bool :=
  decide (omitEdge x ≠ i)

theorem omitted_prob (hp : Valid p) (omitEdge : α → Fin 3) {i : Fin 3}
    (hi : p.prob (spoke omitEdge i) true = 2/3) : p.prob omitEdge i = 1/3 := by
  have h : p.prob omitEdge i = p.prob (spoke omitEdge i) false := by
    rw [Law.prob_mean,Law.prob_mean]
    simp [spoke]
  rw [h,hp.false_prob,hi]
  norm_num

theorem three_cut_law {left : α → Fin 3} {right : β → Fin 3}
    (hp : Valid p) (hq : Valid q)
    (hl : ∀ i, p.prob (spoke left i) true = 2/3)
    (hr : ∀ i, q.prob (spoke right i) true = 2/3) :
    Certificate left right p q := by
  refine correct hp hq ((same_iff_prob hp hq).mpr ?_)
  intro s
  rw [omitted_prob hp left (hl s),omitted_prob hq right (hr s)]

/-- An inherited single-edge event keeps its marginal on either side. -/
theorem Certificate.prob_fst {left : α → σ} {right : β → σ}
    (h : Certificate left right p q) (event : α → Bool) (b : Bool) :
    (couple left right p q).prob (fun z => event z.1) b = p.prob event b := by
  rw [Law.prob_mean,Law.prob_mean]
  exact h.mean_fst (fun x => if event x = b then 1 else 0)

theorem Certificate.prob_snd {left : α → σ} {right : β → σ}
    (h : Certificate left right p q) (event : β → Bool) (b : Bool) :
    (couple left right p q).prob (fun z => event z.2) b = q.prob event b := by
  rw [Law.prob_mean,Law.prob_mean]
  exact h.mean_snd (fun x => if event x = b then 1 else 0)

end Poly.Coupling
