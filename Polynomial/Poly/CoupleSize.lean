import Poly.CoupleStage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! # Invariants on the binary codes of all intermediate lists -/

namespace Poly.Coupling.Machine
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

theorem cell_size {α} (enc : α ↪ List Bool) (x : Cell α) :
    (encCell enc x).length = 2 * (enc x.value).length + 1 + x.mass.size := by
  change (encPair enc encNat (x.value,x.mass)).length = _
  rw [length_encPair]
  simp [encNat_apply,Nat.size_eq_bits_len]

theorem list_cons {α} (enc : α ↪ List Bool) (xs : List α) (x : α) :
    (encList enc (x :: xs)).length = 2 * (enc x).length + 1 + (encList enc xs).length := by
  simp only [length_encList,List.map_cons,List.sum_cons]

theorem list_append {α} (enc : α ↪ List Bool) (xs ys : List α) :
    (encList enc (xs ++ ys)).length = (encList enc xs).length + (encList enc ys).length := by
  simp only [length_encList,List.map_append,List.sum_append]

theorem spend_size (x : Cell Tag) (xs : Rows Tag) (m : ℕ) :
    (encList encR (spend x xs m)).length ≤ (encList encR (x :: xs)).length := by
  rw [list_cons]
  unfold spend
  split
  · omega
  have := Nat.size_le_size (Nat.sub_le x.mass m)
  rw [list_cons,cell_size,cell_size]
  dsimp only
  omega

theorem probe_shape {ys zs : Rows Tag} {y : Cell Tag} {k : ℕ}
    (h : (probe Prod.fst k ys).1 = some (y,zs)) :
    ∃ a b, ys = a ++ y :: b ∧ zs = a ++ b := by
  rw [← found_eq,found] at h
  have he := List.take_append_drop (marked k ys) ys
  cases hd : ys.drop (marked k ys) with
  | nil => simp [hd] at h
  | cons z bs =>
    simp only [hd,Option.some.injEq,Prod.mk.injEq] at h
    rw [hd,h.1] at he
    exact ⟨_,bs,he.symm,h.2.symm⟩

/-- The first two lists shrink in encoded size, and each output row
takes at most a linear number of bits. -/
def Limit (n i : ℕ) (s : State) :=
  (encIn s.1).length ≤ n ∧ (encOut s.2).length ≤ i * (6*n + 9)

theorem preserve {s : State} {n i : ℕ} (h : Limit n i s) : Limit n (i+1) (advance s) := by
  have h₀ : Limit n (i+1) s :=
    ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  obtain ⟨⟨xs,ys⟩,out⟩ := s
  cases xs with
  | nil => exact h₀
  | cons x xs =>
    simp only [advance]
    cases hp : (probe Prod.fst x.value.1 ys).1 with
    | none => exact h₀
    | some pair =>
      obtain ⟨y,zs⟩ := pair
      obtain ⟨a,b,rfl,rfl⟩ := probe_shape hp
      let m := min x.mass y.mass
      have h₁ := spend_size x xs m
      have h₂ := spend_size y (a ++ b) m
      have hi : (encIn (x :: xs,a ++ y :: b)).length ≤ n := h.1
      have ho : (encOut out).length ≤ i * (6*n + 9) := h.2
      simp only [length_encPair] at hi
      simp only [list_append,list_cons] at h₂ hi
      constructor
      · simp only [length_encPair]
        unfold m at h₁ h₂
        rw [list_cons] at h₁
        omega
      change (encOut (out ++ [⟨(x.value,y.value),m⟩])).length ≤ _
      rw [list_append,list_cons,cell_size,length_encPair,Nat.succ_mul i (6*n+9)]
      have ht : m.size ≤ x.mass.size := Nat.size_le_size (Nat.min_le_left _ _)
      rw [cell_size,cell_size] at hi
      simp only [encOut,encO] at ho ⊢
      simp only [show (encList (encCell (encPair encTag encTag)) []).length = 0 from rfl] 
      omega

theorem rounds_le (i : Input) : rounds i ≤ (encIn i).length := by
  rw [rounds,length_encPair]
  have := length_le_length_encList encR i.1
  have := length_le_length_encList encR i.2
  omega

theorem limit_size {s : State} {n i : ℕ} (hi : i ≤ n) (h : Limit n i s) :
    (encState s).length ≤ 12 * (n+1)^2 := by
  rw [length_encPair]
  have h₁ := h.1
  have h₂ := h.2.trans (Nat.mul_le_mul_right _ hi)
  nlinarith

end Poly.Coupling.Machine
