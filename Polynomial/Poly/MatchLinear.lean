import Poly.MatchOddCut

/-! # Standard bounded LP for a pair min-cut

There are |V|+|E| variables and two rows per edge besides the box
and the two terminal inequalities. Only the objective uses capacities.
-/
namespace Poly.Matching.Linear
open Finset Cuts
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {a b : E → V} {s t : V} {z : Point E}

structure LP (I J : Type) where
  coeff : I → J → ℚ
  rhs : I → ℚ
  obj : J → ℚ

variable {I J : Type} [Fintype J]

def Allowed (L : LP I J) (y : J → ℚ) : Prop :=
  (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ ∀ i, ∑ j, L.coeff i j * y j ≤ L.rhs i

def Value (L : LP I J) (y : J → ℚ) := ∑ j, L.obj j * y j

abbrev Solver (I J : Type) := LP I J → (J → ℚ)

def Exact (solve : Solver I J) : Prop :=
  ∀ L, (∃ y, Allowed L y) → Allowed L (solve L) ∧
    ∀ y, Allowed L y → Value L (solve L) ≤ Value L y

abbrev Rows (E : Type) := Bool ⊕ E × Bool
abbrev Cols (V E : Type) := V ⊕ E

def entry {X : Type} [DecidableEq X] (i j : X) : ℚ := if i = j then 1 else 0

variable [DecidableEq E]

def matrix (a b : E → V) (z : Point E) (s t : V) : LP (Rows E) (Cols V E) where
  coeff
    | .inl false => fun j => - entry (.inl s) j
    | .inl true => entry (.inl t)
    | .inr (e,false) => fun j => entry (.inl (a e)) j - entry (.inl (b e)) j - entry (.inr e) j
    | .inr (e,true) => fun j => entry (.inl (b e)) j - entry (.inl (a e)) j - entry (.inr e) j
  rhs
    | .inl false => -1
    | _ => 0
  obj := Sum.elim (fun _ => 0) z.r

theorem sum_entry [DecidableEq J] (i : J) (y : J → ℚ) : ∑ j, entry i j * y j = y i := by
  simp [entry,ite_mul]

structure Potential (a b : E → V) (s t : V) (p : V → ℚ) : Prop where
  box : ∀ v, 0 ≤ p v ∧ p v ≤ 1
  src : p s = 1
  dst : p t = 0

def lift (a b : E → V) (p : V → ℚ) : Cols V E → ℚ :=
  Sum.elim p fun e => |p (a e) - p (b e)|

def energy (a b : E → V) (z : Point E) (p : V → ℚ) :=
  ∑ e, z.r e * |p (a e) - p (b e)|

theorem obj_eq (y : Cols V E → ℚ) :
    Value (matrix a b z s t) y = ∑ e, z.r e * y (.inr e) := by
  simp [Value,matrix,Fintype.sum_sum_type]

theorem lift_ok {p : V → ℚ} (h : Potential a b s t p) (z : Point E) :
    Allowed (matrix a b z s t) (lift a b p) := by
  constructor
  · rintro (v|e)
    · exact h.box _
    change 0 ≤ |p (a e)-p (b e)| ∧ |p (a e)-p (b e)| ≤ 1
    exact ⟨abs_nonneg _,abs_le.mpr (by constructor <;> linarith [(h.box (a e)).1,
      (h.box (a e)).2,(h.box (b e)).1,(h.box (b e)).2])⟩
  rintro (β|⟨e,β⟩) <;> cases β <;>
    simp only [matrix,neg_mul,sub_mul,sum_neg_distrib,sum_sub_distrib,sum_entry]
  · simp [lift,h.src]
  · simp [lift,h.dst]
  · exact sub_nonpos.mpr (le_abs_self _)
  exact sub_nonpos.mpr ((le_abs_self (p (b e) - p (a e))).trans_eq (abs_sub_comm _ _))

theorem project {y : Cols V E → ℚ} (h : Allowed (matrix a b z s t) y)
    (hp : ∀ e, 0 ≤ z.r e) :
    Potential a b s t (fun i => y (.inl i)) ∧
    energy a b z (fun i => y (.inl i)) ≤ Value (matrix a b z s t) y := by
  have hs := h.2 (.inl false)
  have ht := h.2 (.inl true)
  simp only [matrix,neg_mul,sum_neg_distrib,sum_entry] at hs ht
  refine ⟨⟨fun v => h.1 _,le_antisymm (h.1 _).2 (neg_le_neg_iff.mp hs),
    le_antisymm ht (h.1 _).1⟩,?_⟩
  rw [obj_eq]
  apply sum_le_sum
  intro e _
  have h₁ := h.2 (.inr (e,false))
  have h₂ := h.2 (.inr (e,true))
  simp only [matrix,sub_mul,sum_sub_distrib,sum_entry] at h₁ h₂
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (hp e)

end Poly.Matching.Linear
