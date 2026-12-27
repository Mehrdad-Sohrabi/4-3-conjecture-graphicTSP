import Std

/-! # The cut recursion of Section 4
Only actual (nontrivial) three-edge splits are allowed. This matters since
triple-edge pieces have zero weight in the potential n - 2. The potential
below pays for them too, so the bound counts *all* calls.
-/
namespace Poly.Splits

inductive Tree : Nat → Type
| leaf (n : Nat) (hn : 2 ≤ n) : Tree n
| two {a b : Nat} (l : Tree a) (r : Tree b) : Tree (a+b)
| three {a b : Nat} (ha : 4 ≤ a) (hb : 4 ≤ b) (l : Tree a) (r : Tree b) :
    Tree (a+b-2)

namespace Tree
variable {n : Nat}

def nodes : {n : Nat} → Tree n → Nat
| _, leaf _ _ => 1
| _, two l r => l.nodes + r.nodes + 1
| _, three _ _ l r => l.nodes + r.nodes + 1

def totalOrder : {n : Nat} → Tree n → Nat
| _, leaf k _ => k
| _, two l r => l.totalOrder + r.totalOrder
| _, three _ _ l r => l.totalOrder + r.totalOrder

theorem lower (t : Tree n) : 2 ≤ n := by
  induction t <;> omega

def potential (n : Nat) := if n ≤ 2 then 1 else 2*n-5

theorem node_bound (t : Tree n) : t.nodes ≤ potential n := by
  induction t with
  | leaf n h => simp only [nodes, potential]; split <;> omega
  | two l r h k =>
    have := l.lower
    have := r.lower
    simp only [nodes, potential] at *
    split at h <;> split at k <;> split <;> omega
  | three ha hb l r h k =>
    simp only [nodes, potential] at *
    split at h <;> split at k <;> split <;> omega

theorem charge (t : Tree n) : t.totalOrder + 1 ≤ n + t.nodes := by
  induction t <;> simp only [nodes, totalOrder] at * <;> omega

theorem linear (t : Tree n) : t.nodes ≤ 2*n ∧ t.totalOrder ≤ 3*n := by
  have b := t.node_bound
  have c := t.charge
  have := t.lower
  unfold potential at b
  split at b <;> omega

/-- Upper bound on the number of candidates in the Section 3 test for
two specified statuses on each of two cycles. A call with k vertices
has at most k choices for each of its four positions. -/
def trials : {n : Nat} → Tree n → Nat
| _, leaf k _ => k^4
| _, two l r => l.trials + r.trials
| _, three _ _ l r => l.trials + r.trials

theorem trials_bound (t : Tree n) (N : Nat) (hn : n ≤ N) :
    t.trials ≤ t.nodes * N^4 := by
  induction t with
  | leaf n h => simpa [trials,nodes] using Nat.pow_le_pow_left hn 4
  | two l r h k =>
    have := l.lower
    have := r.lower
    simp only [trials, nodes, Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add (h (by omega)) (k (by omega))) (Nat.le_add_right _ _)
  | three ha hb l r h k =>
    simp only [trials, nodes, Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add (h (by omega)) (k (by omega))) (Nat.le_add_right _ _)

theorem trial_count (t : Tree n) : t.trials ≤ 2*n*n^4 :=
  Nat.le_trans (t.trials_bound n (Nat.le_refl _)) (Nat.mul_le_mul_right _ t.linear.1)

end Tree
end Poly.Splits
