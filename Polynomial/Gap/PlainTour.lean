import Gap.PlainParity
noncomputable section
open Finset
open scoped Classical
namespace Gap
open Labelled
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def leaves (p : V → V) (r : V) := univ.filter fun v => v ≠ r ∧ ¬ Child p v

namespace Plain
variable (T : Plain G)

theorem expenses : (∑ e, price T.reserve e) ≤
    4 * ((Fintype.card V : ℝ) - 1) + 2 * (leaves T.p T.r).card := by
  let linked (v : T.P) := ∃ e : ↥T.L, e.val.1 = v.val
  let m := fun e : ↥T.L => (⟨e.val.1,T.link_tail e⟩ : T.P)
  have inj : Function.Injective m := fun e d h =>
    Subtype.ext (T.unique _ e.property _ d.property (congrArg Subtype.val h))
  have hcard : Fintype.card ↥T.L ≤ (univ.filter linked).card := by
    rw [← card_univ]
    exact card_le_card_of_injOn m (fun e _ => mem_filter.mpr ⟨mem_univ _,e,rfl⟩) inj.injOn
  have leaf : (univ.filter (fun v : T.P => ¬ Child T.p v.val)).card ≤
      (leaves T.p T.r).card := by
    exact card_le_card_of_injOn Subtype.val
      (fun v hv => mem_filter.mpr ⟨mem_univ _,v.property,(mem_filter.mp hv).2⟩)
      Subtype.val_injective.injOn
  have nv : Fintype.card T.P + 1 = Fintype.card V := by
    rw [Fintype.card_subtype_compl (fun v => v = T.r)]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.r⟩
    simp; omega
  have loc : (∑ v : T.P, price T.reserve (.inl v)) +
      ((univ.filter linked).card : ℝ) * 2 ≤
      (Fintype.card T.P : ℝ) * 4 +
      ((univ.filter (fun v : T.P => ¬ Child T.p v.val)).card : ℝ) * 2 := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      sum_mul, ← sum_add_distrib]
    rw [show (Fintype.card T.P : ℝ) * 4 = ∑ _ : T.P, (4 : ℝ) by simp,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    unfold price reserve linked
    split_ifs <;> simp_all only [decide_eq_true_eq] <;> norm_num; tauto
  rw [Fintype.sum_sum_type]
  have hl : (∑ e : ↥T.L, price T.reserve (.inr e)) = (Fintype.card ↥T.L : ℝ) * 2 := by
    simp [price,reserve]
  rw [hl]
  linarith [Nat.cast_le (α:=ℝ) |>.mpr hcard, Nat.cast_le (α:=ℝ) |>.mpr leaf,
    show (Fintype.card T.P : ℝ) + 1 = Fintype.card V by exact_mod_cast nv]

set_option maxHeartbeats 1000000 in
theorem tour : ∃ t, Tour G t ∧
    3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * (leaves T.p T.r).card := by
  obtain ⟨I,inst,p,B,hp,hs,hB,hm⟩ := parity T.a T.b T.loopless T.bridgeless
  let C := fun i => B i ∘ T.lift
  let M := fun i => matrix T.tail T.head (copies T.reserve (C i))
  have hn : (univ : Finset I).Nonempty := by
    by_contra! h
    simp [h] at hs
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (M i)) hn
  refine ⟨M i, matrix_tour _ _ _ T.adj (fun v => copies_even _ _ _
    (T.project (B i) (fun u => (hB i u).1) v)) T.r T.f T.desc
      (T.escape _ (fun u => (hB i u).2)),?_⟩
  calc
    _ = (∑ j, p j) * (3 * length (M i)) := by rw [hs,one_mul]
    _ ≤ ∑ j, p j * (3 * length (M j)) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hp j)
    _ = ∑ e, price T.reserve e := by
      simp only [M,matrix_length,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun e _ => mean_price p C hs (fun d => hm (T.lift d)) T.reserve e
    _ ≤ _ := T.expenses

end Plain
end Gap
