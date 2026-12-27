import Poly.TrimData
import Poly.TrimChange
import Poly.TrimPick

namespace Poly.Trim
open Gap Gap.Slots Finset
open Face.Raw Face

variable {n : ℕ} {Z X : Grid} {G : SimpleGraph (Fin n)}
    {z x : Fin n → Fin n → ℝ} {A : Rows} {H : List ℕ}

noncomputable def readGrid (n : ℕ) (Q : Grid) := realify (value n Q)

theorem entry_eq (Q : Grid) (i j : Fin n) :
    (entry Q i.val j.val : ℝ) = readGrid n Q i j := rfl

theorem score_eq (Q : Grid) (i : Fin n) :
    (score n Q i.val : ℝ) = deg (readGrid n Q) i := by
  change ((each n (entry Q i.val)).sum : ℝ) = _
  rw [fin_each,enum,List.sum_ofFn,Rat.cast_sum]
  rfl

theorem layer_clean (n : ℕ) (Q : Grid) (r : ℚ) : Clean n (layer n Q r) := by
  intro i j h
  rw [layer,row_range] at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem layer_codes (Q : Grid) (r : ℚ)
    (h : ∀ i j, G.Adj i j ↔ readGrid n Q i j = (r : ℝ)) :
    Codes (layer n Q r) G := by
  refine ⟨by simp [layer],?_⟩
  intro i j
  rw [layer,row_range,h,← entry_eq]
  simp

theorem initial_codes (hz : HalfOptimal x (readGrid n Z)) :
    Codes (layer n Z (1/2)) (halves (readGrid n Z)) := by
  apply layer_codes
  intro i j
  rw [hz.half_adj]
  norm_num

theorem starts_highs (ha : Codes A G) (hb : Clean n A) (Q : Grid) :
    Starts G (readGrid n Q) (highs n Q A) := by
  refine ⟨fun _ hm => List.mem_range.mp (List.mem_filter.mp hm).1,?_⟩
  intro i
  simp only [highs,List.mem_filter,List.mem_range,i.isLt,true_and,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,empty_iff ha hb,not_not]
  rw [← score_eq]
  norm_cast

theorem read_update (n : ℕ) (A : Rows) (H : List ℕ) :
    readGrid n (update n A H) = adjust n A H := by
  funext i j
  change ((value n (each n (fun i => each n (fun j => bump A H i j))) i j : ℚ) : ℝ) = _
  rw [value_each]
  rfl

theorem read_add (n : ℕ) (Q R : Grid) :
    readGrid n (addGrid n Q R) = readGrid n Q + readGrid n R := by
  funext i j
  change ((value n (each n (fun i => each n (fun j => entry Q i j + entry R i j))) i j : ℚ) : ℝ) = _
  rw [value_each,Rat.cast_add]
  rfl

theorem unit_codes (hz : HalfOptimal x (readGrid n Z)) (D : Grid)
    (hd : Change x (halves (readGrid n Z)) (readGrid n D)) :
    Codes (layer n (addGrid n Z D) 1) (ones (readGrid n Z + readGrid n D)) := by
  apply layer_codes
  intro i j
  rw [Change.unit_iff hz hd,read_add,Rat.cast_one]
  rfl

theorem rest_codes (hz : HalfOptimal x (readGrid n Z)) (D : Grid)
    (hd : Change x (halves (readGrid n Z)) (readGrid n D)) :
    Codes (layer n (addGrid n Z D) (1/2)) (Change.rest _ _ hd) := by
  apply layer_codes
  intro i j
  rw [read_add,Pi.add_apply,Pi.add_apply,Change.expansion hz hd]
  by_cases h : (Change.rest _ _ hd).Adj i j
  · have hu : ¬ (ones (readGrid n Z + readGrid n D)).Adj i j := by
      rw [Change.unit_iff hz hd]
      norm_num [hz.half_adj.mp h.1,h.2]
    norm_num [h,hu]
  by_cases hu : (ones (readGrid n Z + readGrid n D)).Adj i j <;> norm_num [h,hu]

theorem pay_eq (n : ℕ) (D : Grid) :
    elems n ((List.range n).filter fun i => score n D i == -1) =
      univ.filter (fun i => deg (readGrid n D) i = -1) := by
  classical
  ext i
  simp [← score_eq]
  norm_cast

end Poly.Trim
