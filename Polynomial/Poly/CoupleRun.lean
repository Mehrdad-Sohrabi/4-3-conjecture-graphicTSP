import Poly.CoupleCore

/-! Verification of exact coupling and bounds on the measured execution. -/

namespace Poly.Coupling

variable {α β σ : Type} [DecidableEq σ]
variable {left : α → σ} {right : β → σ}
variable {xs : Rows α} {ys : Rows β}

theorem score_move (f : β → Nat) (a : Rows β) (y : Cell β) (b : Rows β) :
    score f (a ++ y :: b) = score f (y :: (a ++ b)) := by
  rw [score_append,score_cons,score_cons,score_append]
  omega

theorem move_mem {a b : Rows β} {y w : Cell β} (h : w ∈ y :: (a ++ b)) :
    w ∈ a ++ y :: b := by
  simp only [List.mem_append,List.mem_cons] at *
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr h)

theorem state_pos (left : α → σ) {x : Cell α} (hx : 0 < x.mass) (xs : Rows α) :
    0 < score (indicator left (left x.value)) (x :: xs) := by
  rw [score_cons,show indicator left (left x.value) x.value = 1 by simp [indicator],Nat.mul_one]
  omega

theorem empty_right (hb : Balanced left right [] ys) (hy : Positive ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons y zs =>
    have h := state_pos right (hy y (by simp)) zs
    rw [← hb,score_nil] at h
    contradiction

theorem balance_step {x : Cell α} {y : Cell β}
    (h : Balanced left right (x :: xs) (y :: ys))
    (he : right y.value = left x.value) {m : Nat} (hx : m ≤ x.mass) (hy : m ≤ y.mass) :
    Balanced left right (spend x xs m) (spend y ys m) := by
  intro s
  have ht := h s
  rw [← score_spend xs hx,← score_spend ys hy] at ht
  have hi : indicator right s y.value = indicator left s x.value := by simp [indicator,he]
  rw [hi] at ht
  exact Nat.add_left_cancel ht

theorem total_spend {x : Cell α} (xs : Rows α) {m : Nat} (hm : m ≤ x.mass) :
    total (spend x xs m) ≤ total (x :: xs) := by
  have h : m + total (spend x xs m) = total (x :: xs) := by
    simpa only [total,Nat.mul_one] using score_spend xs hm (fun _ => 1)
  omega

/-- A certificate of the actual computed rows. Equality of scores for every
observable includes each row's marginal by taking an indicator. -/
structure Matched (left : α → σ) (right : β → σ) (xs : Rows α) (ys : Rows β)
    (o : Trace (α × β)) : Prop where
  support : ∀ z ∈ o.rows, 0 < z.mass ∧ fromRows xs z.value.1 ∧ fromRows ys z.value.2 ∧
    left z.value.1 = right z.value.2
  fst : ∀ f, score (fun z => f z.1) o.rows = score f xs
  snd : ∀ g, score (fun z => g z.2) o.rows = score g ys
  count : o.rounds = o.rows.length
  sparse : o.rows.length ≤ xs.length + ys.length - 1
  peak : o.peak ≤ max (total xs) (total ys)

theorem run_correct (n : Nat) (hl : xs.length + ys.length ≤ n)
    (hx : Positive xs) (hy : Positive ys) (hb : Balanced left right xs ys) :
    Matched left right xs ys (run left right n xs ys) := by
  induction n generalizing xs ys with
  | zero =>
    have h₁ : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have h₂ : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs ys
    constructor <;> simp [run]
  | succ n ih =>
    cases xs with
    | nil =>
      obtain rfl := empty_right hb hy
      constructor <;> simp [run]
    | cons x xs =>
      have hxp := hx x (by simp)
      have ht := state_pos left hxp xs
      rw [hb] at ht
      obtain ⟨a,y,b,rfl,he,_,hp⟩ := probe_found ht
      let m := min x.mass y.mass
      have mx : m ≤ x.mass := Nat.min_le_left _ _
      have my : m ≤ y.mass := Nat.min_le_right _ _
      have hys : Positive (y :: (a ++ b)) := fun w hw => hy _ (move_mem hw)
      have hyp := hys y (by simp)
      have hb' : Balanced left right (x :: xs) (y :: (a ++ b)) := by
        intro s
        rw [hb,score_move]
      have hlen := consume_length x xs y (a ++ b)
      have drop : (spend x xs m).length + (spend y (a ++ b) m).length ≤
          xs.length + a.length + b.length + 1 := by
        rw [List.length_append] at hlen
        unfold m
        omega
      simp only [List.length_append,List.length_cons] at hl
      have step := ih (by exact show
          (spend x xs m).length + (spend y (a ++ b) m).length ≤ n by omega)
        (spend_positive (fun z hz => hx _ (List.mem_cons_of_mem _ hz)) m)
        (spend_positive (fun z hz => hys _ (List.mem_cons_of_mem _ hz)) m)
        (balance_step hb' he mx my)
      rw [run,hp]
      constructor
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hm
        · exact ⟨by change 0 < min x.mass y.mass; omega,
            ⟨x,by simp,rfl⟩,⟨y,by simp,rfl⟩,he.symm⟩
        obtain ⟨hpos,h₁,h₂,h₃⟩ := step.support w hm
        obtain ⟨z,hz,hz'⟩ := spend_from h₂
        exact ⟨hpos,spend_from h₁,⟨z,move_mem hz,hz'⟩,h₃⟩
      · intro f
        rw [score_cons,step.fst]
        exact score_spend xs mx f
      · intro f
        rw [score_cons,step.snd,score_move]
        exact score_spend (a ++ b) my f
      · exact congrArg Nat.succ step.count
      · simp only [List.length_cons,List.length_append]
        have := step.sparse
        unfold m at *
        omega
      · have hm : total (a ++ y :: b) = total (y :: (a ++ b)) := score_move _ a y b
        rw [hm]
        have := step.peak
        have h₁ := total_spend xs mx
        have h₂ := total_spend (a ++ b) my
        rw [total_cons] at h₁ h₂
        simp only [total_cons]
        unfold m at *
        omega

theorem greedy_correct (hx : Positive xs) (hy : Positive ys) (hb : Balanced left right xs ys) :
    Matched left right xs ys (greedy left right xs ys) :=
  run_correct _ (Nat.le_refl _) hx hy hb

/-- This runtime bound also holds if the state distributions disagree.
A failed attempt scans the right list once and halts. -/
theorem run_time (left : α → σ) (right : β → σ) (n : Nat) (xs : Rows α) (ys : Rows β) :
    (run left right n xs ys).rounds ≤ n ∧
    (run left right n xs ys).tests ≤ (run left right n xs ys).rounds * ys.length := by
  induction n generalizing xs ys with
  | zero => simp [run]
  | succ n ih =>
    cases xs with
    | nil => simp [run]
    | cons x xs =>
      have hk := probe_tests right (left x.value) ys
      rw [run]
      cases hp : probe right (left x.value) ys with
      | mk opt k =>
        rw [hp] at hk
        change k ≤ _ at hk
        cases opt with
        | none => simp [hk]
        | some pair =>
          obtain ⟨y,zs⟩ := pair
          let m := min x.mass y.mass
          have h₁ := probe_length hp
          have h₂ := spend_length y zs m
          obtain ⟨hr,ht⟩ := ih (spend x xs m) (spend y zs m)
          refine ⟨Nat.succ_le_succ hr,?_⟩
          rw [Nat.succ_mul]
          exact Nat.add_le_add (Nat.le_trans ht (Nat.mul_le_mul_left _ (by omega))) hk

theorem greedy_time (left : α → σ) (right : β → σ) (xs : Rows α) (ys : Rows β) :
    (greedy left right xs ys).rounds ≤ xs.length + ys.length ∧
    (greedy left right xs ys).tests ≤ (xs.length + ys.length) * ys.length := by
  obtain ⟨hr,ht⟩ := run_time left right (xs.length + ys.length) xs ys
  exact ⟨hr,Nat.le_trans ht (Nat.mul_le_mul_right _ hr)⟩

end Poly.Coupling
