import Poly.PruneTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! # Exact transformation of signed prices
The encoding estimates and certified rational fold below are adapted
from BSS Block/NetThirds.lean and Block/NetPolyTime.lean (Apache 2.0).
-/
namespace Poly.Affine
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Prune
variable {α : Type} {input : α ↪ List Bool}

theorem length_encList_eq (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a ↦ 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, length_frame]

/-- Denominator and numerator of a sum of rationals. -/
theorem sum_bounds (l : List ℚ) : l.sum.den ≤ (l.map Rat.den).prod ∧
    l.sum.num.natAbs ≤ (l.map fun q ↦ q.num.natAbs).sum * (l.map Rat.den).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    have hd := Rat.den_add_le q l.sum
    have hn := Rat.natAbs_num_add_le q l.sum
    have hq := q.pos
    refine ⟨hd.trans (Nat.mul_le_mul_left _ h1), hn.trans ?_⟩
    set P := (l.map Rat.den).prod
    set A := (l.map fun q ↦ q.num.natAbs).sum
    have e1 : q.num.natAbs * l.sum.den ≤ q.num.natAbs * (q.den * P) :=
      Nat.mul_le_mul_left _ (h1.trans (Nat.le_mul_of_pos_left _ hq))
    have e2 : l.sum.num.natAbs * q.den ≤ A * (q.den * P) := by
      calc l.sum.num.natAbs * q.den ≤ A * P * q.den := Nat.mul_le_mul_right _ h2
        _ = A * (q.den * P) := by ring
    calc q.num.natAbs * l.sum.den + l.sum.num.natAbs * q.den
        ≤ q.num.natAbs * (q.den * P) + A * (q.den * P) := Nat.add_le_add e1 e2
      _ = (q.num.natAbs + A) * (q.den * P) := by ring

theorem size_prod_le (l : List ℕ) : l.prod.size ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (Nat.size_mul_le _ _).trans (by omega)

theorem size_sum_le (l : List ℕ) : l.sum.size ≤ (l.map fun a ↦ a.size + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (Nat.size_add_le _ _).trans (by omega)

/-- The encoded length of a sum of rationals is linear in the encoded length of the list. -/
theorem length_encRat_sum_le (l : List ℚ) :
    (encRat l.sum).length ≤ 2 * (encList encRat l).length + 6 := by
  obtain ⟨h1, h2⟩ := sum_bounds l
  have s1 := Nat.size_le_size h1
  have s2 := (Nat.size_le_size h2).trans (Nat.size_mul_le _ _)
  have p1 := size_prod_le (l.map Rat.den)
  have p2 := size_sum_le (l.map fun q ↦ q.num.natAbs)
  rw [length_encRat, length_encList_eq]
  rw [List.map_map] at p1 p2
  have key : ∀ q ∈ l, (Function.comp (fun a ↦ a.size + 1) fun q : ℚ ↦ q.num.natAbs) q * 2 +
      (Nat.size ∘ Rat.den) q * 3 ≤ 2 * (2 * (encRat q).length + 1) := by
    intro q _
    simp only [Function.comp, length_encRat]
    omega
  have := List.sum_le_sum key
  simp only [List.sum_map_add, List.sum_map_mul_right] at this
  rw [List.sum_map_mul_left] at this
  omega

/-- **The sum of a list of rationals** is computed in polynomial time. -/
theorem ratSum_polytime :
    ComputableInPolyTime (fun l : List ℚ ↦ l.sum) (encList encRat) encRat := by
  have h : (fun l : List ℚ ↦ l.sum) = fun l ↦ l.foldl (fun a b ↦ a + b) 0 :=
    funext fun l ↦ List.sum_eq_foldl
  rw [h]
  refine foldl' (encA := encRat) (encL := encList encRat) (encB := encRat) (list := id)
    (init := fun _ ↦ 0) (step := fun a b ↦ a + b) id' (const 0) rat_add
    (B := fun l ↦ 2 * (encList encRat l).length + 6)
    (PolyBounded.of_forall_le 8 1 fun l ↦ by simp only [pow_one]; omega) (fun l i _ ↦ ?_)
  rw [← List.sum_eq_foldl]
  have := length_encList_le_of_sublist encRat (List.take_sublist i (id l))
  exact (length_encRat_sum_le _).trans (by simp only [id] at this ⊢; omega)

@[fun_prop] theorem ratSum' {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a ↦ (f a).sum) input encRat :=
  ratSum_polytime.comp hf


def mag (x : ℚ) : ℚ := if x < 0 then -x else x

def bonus (w : List ℚ) : ℚ := (w.map mag).sum + 1

def changePrice (D : List ℕ) (m : ℚ) (uv : ℕ × ℕ) (w : ℚ) : ℚ :=
  w - m * ((if D.contains uv.1 then 1 else 0) + (if D.contains uv.2 then 1 else 0))

abbrev PriceInput := MGraph × List ℕ × List ℚ
abbrev encPrice := encPair encMGraph (encPair (encList encUnary) (encList encRat))

def prices (x : PriceInput) : List ℚ :=
  (x.1.edges.zip x.2.2).map fun p => changePrice x.2.1 (bonus x.2.2) p.1 p.2

@[fun_prop] theorem mag_time {f : α → ℚ} (h : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun x => mag (f x)) input encRat := by
  unfold mag
  polytime

@[fun_prop] theorem bonus_time {f : α → List ℚ}
    (h : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun x => bonus (f x)) input encRat := by
  unfold bonus
  polytime

theorem prices_time : ComputableInPolyTime prices encPrice (encList encRat) := by
  have hz : ComputableInPolyTime (fun x : PriceInput => x.1.edges.zip x.2.2)
      encPrice (encList (encPair (encPair encUnary encUnary) encRat)) :=
    (zip _ _).comp ((Matching.edges' (fst _ _)).prod (snd _ _).snd')
  unfold prices
  refine mapWithInput hz ?_
  unfold changePrice encPrice
  polytime

end Poly.Affine
