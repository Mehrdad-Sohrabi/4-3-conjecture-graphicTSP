import Poly.Splits
import Poly.CoupleLaw

/-! # Simultaneous bounds through the full decomposition
Internal nodes use the actual greedy coupling and then a deterministic
map on compatible records. Only the laws at the leaves are supplied.
-/
namespace Poly.Splits
open Coupling

variable {α : Type}

structure Join (α : Type) where
  left : α → Nat
  right : α → Nat
  splice : α × α → α

inductive Task (α : Type) : {n : Nat} → Tree n → Type
| base {k : Nat} {hk : 2 ≤ k} (p : Law α) : Task α (.leaf k hk)
| glue2 {a b} {l : Tree a} {r : Tree b} (i : Task α l) (j : Task α r)
    (z : Join α) : Task α (.two l r)
| glue3 {a b} {ha : 4 ≤ a} {hb : 4 ≤ b} {l : Tree a} {r : Tree b}
    (i : Task α l) (j : Task α r) (z : Join α) : Task α (.three ha hb l r)

structure Data (α : Type) where
  p : Law α
  tests : Nat
  peak : Nat

def combine (z : Join α) (a b : Data α) : Data α :=
  let e := evaluate z.left z.right a.p b.p
  ⟨(Law.mk (a.p.den*b.p.den) e.rows).map z.splice,
   a.tests + b.tests + e.tests, max (max a.peak b.peak) e.peak⟩

variable {n : Nat} {t : Tree n}

def run : {k : Nat} → {s : Tree k} → Task α s → Data α
| _, _, .base p => ⟨p,0,p.den⟩
| _, _, .glue2 i j z => combine z (run i) (run j)
| _, _, .glue3 i j z => combine z (run i) (run j)

/-- W rows and B bits per leaf. No bounds are assumed on any intermediate
law, which may contain records from many nested calls. -/
def Ready (W B : Nat) : {k : Nat} → {s : Tree k} → Task α s → Prop
| _, _, .base p => Valid p ∧ p.cells.length ≤ W ∧ p.den < 2^B
| _, _, .glue2 i j z => Ready W B i ∧ Ready W B j ∧ Same z.left z.right (run i).p (run j).p
| _, _, .glue3 i j z => Ready W B i ∧ Ready W B j ∧ Same z.left z.right (run i).p (run j).p

structure Bounds (W B k : Nat) (d : Data α) : Prop where
  valid : Valid d.p
  length : d.p.cells.length ≤ k * W
  calls : d.tests ≤ k * ((k*W)*(k*W))
  den : d.p.den < 2^(k*B)
  peak : d.peak < 2^(k*B)

variable {W B i j : Nat} {a b : Data α}

theorem joint {z : Join α} (x : Bounds W B i a) (y : Bounds W B j b)
    (h : Same z.left z.right a.p b.p) : Bounds W B (i+j+1) (combine z a b) := by
  have c := correct x.valid y.valid h
  have he : (combine z a b).p = (couple z.left z.right a.p b.p).map z.splice := rfl
  have hw := Nat.add_le_add x.length y.length
  rw [← Nat.add_mul] at hw
  let K := (i+j+1)*W
  have h₁ : i*W ≤ K := Nat.mul_le_mul_right _ (by omega)
  have h₂ : j*W ≤ K := Nat.mul_le_mul_right _ (by omega)
  have h₃ : a.p.cells.length + b.p.cells.length ≤ K :=
    Nat.le_trans hw (Nat.mul_le_mul_right _ (by omega))
  have ha := Nat.le_trans x.calls (Nat.mul_le_mul_left i (Nat.mul_le_mul h₁ h₁))
  have hb := Nat.le_trans y.calls (Nat.mul_le_mul_left j (Nat.mul_le_mul h₂ h₂))
  have hc := Nat.le_trans (evaluate_bound z.left z.right a.p b.p).2
    (Nat.mul_le_mul h₃ (Nat.le_trans y.length h₂))
  have hd := denominator_bits x.den y.den
  have hle : 2^(i*B+j*B) ≤ (2:Nat)^((i+j+1)*B) :=
    Nat.pow_le_pow_right (by decide) (by simp only [Nat.add_mul]; omega)
  have hm := Nat.lt_of_lt_of_le hd hle
  constructor
  · rw [he]; exact c.valid.map z.splice
  · rw [he,Law.length_map]; have := c.sparse; unfold K at *; omega
  · change a.tests + b.tests + (evaluate z.left z.right a.p b.p).tests ≤ (i+j+1) * (K*K)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ha hb) hc
  · exact hm
  · have hp := Nat.lt_of_lt_of_le x.peak (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (i*B) (j*B))) hle)
    have hq := Nat.lt_of_lt_of_le y.peak (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (j*B) (i*B))) hle)
    have ht := Nat.lt_of_le_of_lt c.peak hm
    simp only [combine]
    omega

theorem all_bounds (q : Task α t) (h : Ready W B q) : Bounds W B t.nodes (run q) := by
  induction q with
  | base p =>
    obtain ⟨hp,hl,hd⟩ := h
    simp only [run,Tree.nodes]
    exact ⟨hp,by simpa only [Nat.one_mul] using hl,Nat.zero_le _,by simpa only [Nat.one_mul] using hd,by simpa only [Nat.one_mul] using hd⟩
  | glue2 i j z ih jh => exact joint (ih h.1) (jh h.2.1) h.2.2
  | glue3 i j z ih jh => exact joint (ih h.1) (jh h.2.1) h.2.2


/-- Cost of all joins in one tree, including all intermediate lists. -/
theorem total (q : Task α t) (h : Ready W B q) :
    (run q).p.cells.length ≤ 2*n*W ∧
    (run q).tests ≤ 2*n*((2*n*W)*(2*n*W)) ∧
    (run q).p.den < 2^(2*n*B) ∧ (run q).peak < 2^(2*n*B) := by
  have k := t.linear.1
  have a := all_bounds q h
  have w := Nat.mul_le_mul_right W k
  have b := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.mul_le_mul_right B k)
  exact ⟨Nat.le_trans a.length w,Nat.le_trans a.calls (Nat.mul_le_mul k (Nat.mul_le_mul w w)),
    Nat.lt_of_lt_of_le a.den b,Nat.lt_of_lt_of_le a.peak b⟩

end Poly.Splits
