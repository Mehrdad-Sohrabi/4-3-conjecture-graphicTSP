import Poly.LPFlow
import Gap.Ratio
import Gap.Cap

/-! A polynomial-size integer matrix for the initial capped subtour LP. -/
namespace Poly.Face
open Finset Gap
variable {V : Type}

abbrev Cell (V : Type) := (V × V) ⊕ (V × V × V)
abbrev FVec (V : Type) := Cell V → ℤ
abbrev FRow (V : Type) := FVec V × ℤ
abbrev Rule (V : Type) :=
  ((V × V) × Fin 3) ⊕ ((V × V × V) × Fin 3) ⊕ ((V × V) × Bool)

def flowObjective : FVec V := Sum.elim (fun _ => 1) (fun _ => 0)

variable [DecidableEq V]

def coord (p : Cell V) : FVec V := fun j => if j = p then 1 else 0
def arc (t i j : V) := coord (.inr (t,i,j))
def weight (i j : V) := coord (.inl (i,j))
def net (t i : V) : FVec V
  | .inl _ => 0
  | .inr (u,j,_) => if u = t ∧ j = i then 1 else 0

def flowMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) : Rule V → FRow V
  | .inl ((i,j),k) => match k.val with
    | 0 => (-weight i j,0)
    | 1 => (weight i j,if G.Adj i j then 1 else 0)
    | _ => (weight i j - weight j i,0)
  | .inr (.inl ((t,i,j),k)) => match k.val with
    | 0 => (arc t i j - weight i j,0)
    | 1 => (arc t i j + arc t j i,0)
    | _ => (-arc t i j - arc t j i,0)
  | .inr (.inr ((t,i),b)) =>
    if i = t then (0,0) else
    if b then (net t i, if i = s then 2 else 0) else (-net t i,if i = s then -2 else 0)

variable [Fintype V]

omit [DecidableEq V] in
theorem flow_dimensions :
    Fintype.card (Cell V) = Fintype.card V ^ 3 + Fintype.card V ^ 2 ∧
    Fintype.card (Rule V) = 3 * Fintype.card V ^ 3 + 5 * Fintype.card V ^ 2 := by
  simp [Cell,Rule,Fintype.card_sum,Fintype.card_prod]
  constructor <;> ring

def X (u : Cell V → ℝ) : Mat V := fun i j => u (.inl (i,j))
def W (u : Cell V → ℝ) (t : V) : Mat V := fun i j => u (.inr (t,i,j))
def readFlow (y : Cell V → ℚ) : V → V → ℚ := fun i j => y (.inl (i,j))
def fdot (u : Cell V → ℝ) (a : FVec V) : ℝ := ∑ i, (a i : ℝ) * u i

def Matches (u : Cell V → ℝ) (A : Rule V → FRow V) : Prop :=
  ∀ i, fdot u (A i).1 ≤ ((A i).2 : ℝ)

section
variable (u : Cell V → ℝ) (a b : FVec V)
omit [DecidableEq V]
@[simp] theorem fdot_add : fdot u (a+b) = fdot u a + fdot u b := by
  simp [fdot,add_mul,sum_add_distrib]
@[simp] theorem fdot_sub : fdot u (a-b) = fdot u a - fdot u b := by
  simp [fdot,sub_mul,sum_sub_distrib]
@[simp] theorem fdot_neg : fdot u (-a) = -fdot u a := by simp [fdot]
@[simp] theorem fdot_zero : fdot u 0 = 0 := by simp [fdot]
theorem flow_value : fdot u flowObjective = 2 * cost (X u) := by
  simp [flowObjective,fdot,Fintype.sum_sum_type,Fintype.sum_prod_type,X,cost,deg]
  ring
end

variable (u : Cell V → ℝ) (t i j : V)
@[simp] theorem fdot_weight : fdot u (weight i j) = X u i j := by
  simp [fdot,weight,coord,X,ite_mul]
@[simp] theorem fdot_arc : fdot u (arc t i j) = W u t i j := by
  simp [fdot,arc,coord,W,ite_mul]
@[simp] theorem fdot_net : fdot u (net t i) = deg (W u t) i := by
  simp [fdot,net,deg,W,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul]
  rw [Fintype.sum_eq_single t, Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [hj]
  intro u hu; simp [hu]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (s : V)

theorem flowMatrix_iff :
    Matches u (flowMatrix G s) ↔ FlowRows G s (X u) (W u) := by
  constructor
  · intro hu
    have hnn (a b : V) : 0 ≤ X u a b := by
      simpa [flowMatrix] using hu (.inl ((a,b),0))
    have hsym (a b : V) : X u a b ≤ X u b a := by
      simpa [flowMatrix,sub_nonpos] using hu (.inl ((a,b),2))
    have hdeg (d a : V) (hne : a ≠ d) :
        deg (W u d) a = if a = s then 2 else 0 := by
      have h₁ := hu (.inr (.inr ((d,a),true)))
      have h₂ := hu (.inr (.inr ((d,a),false)))
      by_cases h : a = s
      · subst a; simp [flowMatrix,hne] at h₁ h₂ ⊢; linarith
      simp [flowMatrix,hne,h] at h₁ h₂ ⊢; linarith
    refine ⟨fun a b => le_antisymm (hsym a b) (hsym b a),hnn,?_,?_,?_,?_⟩
    · intro a b h
      apply le_antisymm _ (hnn a b)
      simpa [flowMatrix,h] using hu (.inl ((a,b),1))
    · intro a b
      have hh := hu (.inl ((a,b),1))
      by_cases h : G.Adj a b
      · simpa [flowMatrix,h] using hh
      simp [flowMatrix,h] at hh
      linarith
    · intro d
      constructor
      · intro a b
        have h₁ := hu (.inr (.inl ((d,a,b),1)))
        have h₂ := hu (.inr (.inl ((d,a,b),2)))
        simp [flowMatrix] at h₁ h₂; linarith
      · intro a b
        simpa [flowMatrix,sub_nonpos] using hu (.inr (.inl ((d,a,b),0)))
      intro a h h'
      rw [hdeg d a h',ite_eq_right h]
    intro d h
    simpa using hdeg d s (Ne.symm h)
  intro h
  rintro (⟨⟨a,b⟩,k⟩|⟨⟨d,a,b⟩,k⟩|⟨⟨d,a⟩,k⟩)
  · fin_cases k
    · simpa [flowMatrix] using h.nonneg a b
    · by_cases e : G.Adj a b
      · simpa [flowMatrix,e] using h.unit a b
      simp [flowMatrix,e,h.supp a b e]
    simp [flowMatrix,h.symm a b]
  · fin_cases k
    · simpa [flowMatrix,sub_nonpos] using (h.flow d).cap a b
    · simp [flowMatrix,(h.flow d).skew a b]
    simp [flowMatrix,(h.flow d).skew a b]
  · by_cases he : a = d
    · simp [flowMatrix,he]
    by_cases he' : a = s
    · subst a
      cases k <;> simp [flowMatrix,he,h.demand d (Ne.symm he)]
    cases k <;> simp [flowMatrix,he,he',(h.flow d).conserve a he' he]

end Poly.Face
