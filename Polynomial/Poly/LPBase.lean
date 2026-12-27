import Poly.FaceProgram

/-! Integral matrix for the bounded degree-penalty LP. The two blocks of
columns carry the edge coordinates and absolute-value epigraphs. -/
namespace Poly.Face
open Finset Gap
variable {V : Type}

abbrev Col (V : Type) := (V × V) ⊕ V
abbrev Vec (V : Type) := Col V → ℤ
abbrev Ineq (V : Type) := Vec V × ℤ
abbrev Label (V : Type) := ((V × V) × Fin 4) ⊕ (V × Fin 5) ⊕ (V × V × V)
abbrev Labels (rows : Rows V) := Label V ⊕ Fin rows.length

/-- The LP needs only support and one classification bit per vertex. -/
structure Mask (V : Type) where
  present : V → V → Bool
  high : V → Bool

def classify [Fintype V] (x : V → V → ℚ) : Mask V where
  present i j := decide (x i j ≠ 0)
  high i := decide (3 ≤ ∑ j, x i j)

variable [DecidableEq V]

def edge (i j : V) : Vec V := fun a => if a = .inl (i,j) then 1 else 0
def epi (i : V) : Vec V := fun a => if a = .inr i then 1 else 0
def degree (i : V) : Vec V
  | .inl e => if e.1 = i then 1 else 0
  | .inr _ => 0

def baseRow (n : ℕ) (c : Mask V) : Label V → Ineq V
  | .inl ((i,j),a) => match a.val with
    | 0 => (-edge i j,0)
    | 1 => (edge i j,1)
    | 2 => (edge i j - edge j i,0)
    | _ => if c.present i j then (0,0) else (edge i j,0)
  | .inr (.inl (i,a)) => match a.val with
    | 0 => (-epi i,0)
    | 1 => (epi i,n)
    | 2 => (degree i - epi i,2)
    | 3 => (-degree i - epi i,-2)
    | _ => if c.high i then (-degree i,-3) else (0,0)
  | .inr (.inr (i,j,k)) =>
    if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c.high i = false ∧ c.high j = false ∧ c.high k = false
    then (edge i j + edge j k + edge k i,2)
    else (0,0)

def extraRow : Goal V × ℕ → Ineq V
  | (.deviation,m) => (Sum.elim (fun _ => 0) (fun _ => 1),m)
  | (.mass,m) => (Sum.elim (fun _ => 1) (fun _ => 0),m)
  | (.zero e,m) => if m = 0 then (edge e.1 e.2,0) else (0,0)
  | (.entry e,m) => (edge e.1 e.2 + edge e.1 e.2,m)

def matrix (n : ℕ) (c : Mask V) (rows : Rows V) : Labels rows → Ineq V :=
  Sum.elim (baseRow n c) (fun i => extraRow (rows.get i))

variable [Fintype V]

omit [DecidableEq V] in
theorem dimensions (rows : Rows V) :
    Fintype.card (Col V) = Fintype.card V ^ 2 + Fintype.card V ∧
    Fintype.card (Labels rows) = Fintype.card V ^ 3 + 4 * Fintype.card V ^ 2 +
      5 * Fintype.card V + rows.length := by
  simp [Col,Labels,Label,Fintype.card_sum,Fintype.card_prod]
  constructor <;> ring

def zpart (y : Col V → ℝ) : Mat V := fun i j => y (.inl (i,j))
def tpart (y : Col V → ℝ) : V → ℝ := fun i => y (.inr i)

def dot (y : Col V → ℝ) (a : Vec V) : ℝ := ∑ j, (a j : ℝ) * y j
def holds (y : Col V → ℝ) (r : Ineq V) : Prop := dot y r.1 ≤ (r.2 : ℝ)

def Solvable {I : Type} (A : I → Ineq V) : Prop := ∃ y : Col V → ℝ, ∀ i, holds y (A i)

variable (y : Col V → ℝ) (a b : Vec V) (i j : V)

omit [DecidableEq V] in
@[simp] theorem dot_add : dot y (a+b) = dot y a + dot y b := by
  simp [dot,add_mul,sum_add_distrib]
omit [DecidableEq V] in
@[simp] theorem dot_sub : dot y (a-b) = dot y a - dot y b := by
  simp [dot,sub_mul,sum_sub_distrib]
omit [DecidableEq V] in
@[simp] theorem dot_neg : dot y (-a) = -dot y a := by simp [dot]
omit [DecidableEq V] in
@[simp] theorem dot_zero : dot y 0 = 0 := by simp [dot]
@[simp] theorem dot_edge : dot y (edge i j) = zpart y i j := by
  simp [dot,edge,zpart,ite_mul]
@[simp] theorem dot_epi : dot y (epi i) = tpart y i := by
  simp [dot,epi,tpart,ite_mul]
@[simp] theorem dot_degree : dot y (degree i) = deg (zpart y) i := by
  simp [dot,degree,deg,zpart,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul]
  rw [sum_comm]; simp

end Poly.Face
