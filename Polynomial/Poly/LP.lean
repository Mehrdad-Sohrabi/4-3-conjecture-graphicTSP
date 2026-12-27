import Poly.LPSemantics
import Poly.FaceThreshold

/-! Exact reduction to feasibility of bounded linear systems with integer entries. -/
namespace Poly.Face
open Finset Gap
variable {V : Type} [Fintype V] [DecidableEq V] {x z : Mat V} {c : Mask V}
    {y : Col V → ℝ} {rows : Rows V}

omit [DecidableEq V] in
theorem describes_classify (a : V → V → ℚ) : Describes (classify a) (realify a) := by
  constructor
  · intro i j; simp [classify,realify]
  intro i
  simp only [classify,decide_eq_true_eq,deg,realify]
  norm_cast

omit [DecidableEq V] in
theorem in_region :
    z ∈ region x rows ↔ PenaltyFeasible x z ∧ ∀ p ∈ rows, val z p.1 ≤ p.2 := by
  induction rows with
  | nil => simp [region]
  | cons p rows ih =>
    rcases p with ⟨g,n⟩
    simp [region,trim,ih,and_comm,and_left_comm]

noncomputable def lift (z : Mat V) : Col V → ℝ :=
  Sum.elim (fun e => z e.1 e.2) (fun i => |deg z i - 2|)

omit [DecidableEq V] in
theorem lift_bounds (hn : 2 ≤ Fintype.card V) (hz : PenaltyFeasible x z) :
    Bounds (lift z) := by
  intro i
  have hi : 0 ≤ deg z i := sum_nonneg fun j _ => hz.nonneg i j
  have hu : deg z i ≤ Fintype.card V :=
    (sum_le_sum (s := univ) (fun j _ => hz.capped i j)).trans (by simp)
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  exact ⟨le_rfl,abs_le.mpr ⟨by change -_ ≤ deg z i - 2; linarith,
    by change deg z i - 2 ≤ _; linarith⟩⟩

private theorem deviation_row (n : ℕ) :
    holds y (extraRow (.deviation,n)) ↔ ∑ i, tpart y i ≤ (n : ℝ) := by
  simp [holds,extraRow,dot,Fintype.sum_sum_type,tpart]

private theorem mass_row (n : ℕ) :
    holds y (extraRow (.mass,n)) ↔ ∑ i, deg (zpart y) i ≤ (n : ℝ) := by
  simp [holds,extraRow,dot,Fintype.sum_sum_type,Fintype.sum_prod_type,deg,zpart]

private theorem zero_row (e : V × V) (n : ℕ) (h : 0 ≤ zpart y e.1 e.2) :
    holds y (extraRow (.zero e,n)) ↔ val (zpart y) (.zero e) ≤ (n : ℝ) := by
  cases n with
  | zero =>
    by_cases hz : zpart y e.1 e.2 = 0
    · simp [extraRow,holds,val,hz]
    simp [extraRow,holds,val,hz, not_le.mpr (lt_of_le_of_ne' h hz)]
  | succ n =>
    have hn : (1 : ℝ) ≤ (↑(n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [val]
    simp only [extraRow,Nat.succ_ne_zero,↓reduceIte,holds,dot_zero,Int.cast_zero,
      le_refl,true_iff]
    split <;> linarith

theorem projection (hn : 2 ≤ Fintype.card V) (h : Describes c x) :
    Solvable (matrix (Fintype.card V) c rows) ↔ (region x rows).Nonempty := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hz,hb⟩ := (base_iff (y := y) h).mp (fun i => hy (.inl i))
    refine ⟨zpart y,in_region.mpr ⟨hz,?_⟩⟩
    rintro ⟨g,n⟩ hg
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hg
    have hr : holds y (extraRow (rows.get i)) := hy (.inr i)
    rw [hi] at hr
    cases g with
    | mass => exact (mass_row _).mp hr
    | deviation => exact (sum_le_sum (fun i _ => (hb i).1)).trans ((deviation_row _).mp hr)
    | zero e => exact (zero_row e n (hz.nonneg _ _)).mp hr
    | entry e => simpa [holds,extraRow,val,two_mul] using hr
  rintro ⟨z,hz⟩
  obtain ⟨hf,hw⟩ := in_region.mp hz
  refine ⟨lift z,?_⟩
  rintro (i|i)
  · exact (base_iff (y := lift z) h).mpr ⟨hf,lift_bounds hn hf⟩ i
  have hr := hw _ (rows.get_mem i)
  change holds (lift z) (extraRow (rows.get i))
  generalize rows.get i = p at hr ⊢
  rcases p with ⟨g,n⟩
  cases g with
  | mass => exact (mass_row _).mpr hr
  | deviation => exact (deviation_row _).mpr hr
  | zero e => exact (zero_row (y := lift z) e n (hf.nonneg _ _)).mpr hr
  | entry e =>
    simp only [extraRow,holds,dot_add,Int.cast_natCast,dot_edge]
    change z e.1 e.2 + z e.1 e.2 ≤ _
    simpa [val,two_mul] using hr

/-- Only an ordinary LP feasibility primitive is used. -/
abbrev Oracle (V : Type) := {I : Type} → [Fintype I] → (I → Ineq V) → Bool

def Exact (solve : Oracle V) : Prop :=
  ∀ {I : Type} [Fintype I] (A : I → Ineq V), solve A = true ↔ Solvable A

def useLP (solve : Oracle V) (c : Mask V) : Test V :=
  fun rows => solve (matrix (Fintype.card V) c rows)

theorem useLP_correct (hn : 2 ≤ Fintype.card V) (h : Describes c x)
    {solve : Oracle V} (hs : Exact solve) : Answers x (useLP solve c) :=
  fun _ => (hs _).trans (projection hn h)

theorem select_correct {G : SimpleGraph V} {D : List (V × V)}
    {solve : Oracle V} (hs : Exact solve) (hn : 4 ≤ Fintype.card V)
    (hx : Feasible G x) (hc : Capped x) (hd : Covers D x) (h : Describes c x) :
    let z := realify (select (Fintype.card V) D (useLP solve c))
    HalfOptimal x z ∧ penalty z ≤ 2 * (cost x - Fintype.card V) :=
  selected_half hn hx hc hd (useLP_correct (by omega) h hs)

end Poly.Face
