import Poly.CoupleBoundary

/-!
# Splicing cycle lists at a cut

A cycle is represented by its word of edge labels. After deleting the
virtual edge or hub the other cycles are unchanged, and when the cut is
used there is one remaining path per side. Read the two paths from the
first crossing to the second, so the right path is reversed when spliced.
The proofs here concern cycle counts and label incidences on this representation.
-/
namespace Poly.Coupling
variable {α β γ σ : Type}

/-- Unaffected cycles and the cut path. The path field is ignored
when the boundary state has no crossings. -/
structure Fragment (α σ : Type) where
  state : σ
  closed : List (List α)
  path : List α
  deriving Repr, DecidableEq

abbrev Gates (σ γ : Type) := σ → Option (γ × γ)

def twoGates : Gates Bool Bool
  | true => some (false,true)
  | false => none

def threeGates (i : Fin 3) : Option (Fin 3 × Fin 3) :=
  if i = 0 then some (1,2) else if i = 1 then some (0,2) else some (0,1)

abbrev Label (α β γ : Type) := α ⊕ (β ⊕ γ)

def markL (a : α) : Label α β γ := .inl a
def markR (b : β) : Label α β γ := .inr (.inl b)
def markC (c : γ) : Label α β γ := .inr (.inr c)

/-- Contraction and completion count the open path as one cycle when used. -/
def Fragment.cycles (gate : Gates σ γ) (x : Fragment α σ) : ℕ :=
  x.closed.length + if (gate x.state).isSome then 1 else 0

def Fragment.labels (gate : Gates σ γ) (x : Fragment α σ) : List α :=
  x.closed.flatten ++ if (gate x.state).isSome then x.path else []

def splice (gate : Gates σ γ) (z : Fragment α σ × Fragment β σ) :
    List (List (Label α β γ)) :=
  z.1.closed.map (List.map markL) ++ z.2.closed.map (List.map markR) ++
  match gate z.1.state with
  | none => []
  | some (a,b) => [z.1.path.map markL ++ [markC b] ++ z.2.path.reverse.map markR ++ [markC a]]

def crosses [DecidableEq γ] (gate : Gates σ γ) (s : σ) (e : γ) : Bool :=
  match gate s with
  | none => false
  | some (a,b) => decide (e = a ∨ e = b)

theorem splice_count (gate : Gates σ γ) (z : Fragment α σ × Fragment β σ)
    (h : z.1.state = z.2.state) :
    (splice gate z).length + (if (gate z.1.state).isSome then 1 else 0) =
      z.1.cycles gate + z.2.cycles gate := by
  unfold Fragment.cycles splice
  rw [← h]
  cases gate z.1.state <;> simp; omega

theorem mem_splice_left (gate : Gates σ γ) (z : Fragment α σ × Fragment β σ)
    (a : α) :
    markL a ∈ (splice gate z).flatten ↔ a ∈ z.1.labels gate := by
  unfold Fragment.labels splice
  cases gate z.1.state <;> simp [List.mem_flatten,markL,markR,markC]

theorem mem_splice_right (gate : Gates σ γ) (z : Fragment α σ × Fragment β σ)
    (h : z.1.state = z.2.state) (b : β) :
    markR b ∈ (splice gate z).flatten ↔ b ∈ z.2.labels gate := by
  unfold Fragment.labels splice
  rw [← h]
  cases gate z.1.state <;> simp [List.mem_flatten,markL,markR,markC]

theorem mem_splice_cut [DecidableEq γ] (gate : Gates σ γ) (z : Fragment α σ × Fragment β σ)
    (c : γ) :
    markC c ∈ (splice gate z).flatten ↔ crosses gate z.1.state c = true := by
  unfold crosses splice
  cases gate z.1.state <;> simp [List.mem_flatten,markL,markR,markC,or_comm]

theorem crosses_two (s e : Bool) : crosses twoGates s e = s := by
  cases s <;> cases e <;> decide

theorem crosses_three (s e : Fin 3) : crosses threeGates s e = decide (s ≠ e) := by
  fin_cases s <;> fin_cases e <;> decide

theorem three_active (i : Fin 3) : (threeGates i).isSome = true := by
  fin_cases i <;> rfl

end Poly.Coupling
