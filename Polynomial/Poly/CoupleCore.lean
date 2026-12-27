import Std

/-!
# Greedy coupling by boundary state

Each row carries an integer numerator. The implementation never enumerates
the state space, and equality on the outcomes is unnecessary. To retain
the identity of equal-valued rows one can include their input positions
in the outcome type.
-/

namespace Poly.Coupling

variable {α β σ : Type}

structure Cell (α : Type) where
  value : α
  mass : Nat
  deriving Repr, DecidableEq

abbrev Rows (α : Type) := List (Cell α)

/-- An unnormalized expectation, including repeated rows. -/
def score (f : α → Nat) : Rows α → Nat
  | [] => 0
  | x :: xs => x.mass * f x.value + score f xs

def total (xs : Rows α) := score (fun _ => 1) xs

def Positive (xs : Rows α) := ∀ x ∈ xs, 0 < x.mass

def fromRows (xs : Rows α) (a : α) := ∃ x ∈ xs, x.value = a

variable [DecidableEq σ]

def indicator (state : α → σ) (s : σ) (a : α) : Nat :=
  if state a = s then 1 else 0

def Balanced (left : α → σ) (right : β → σ) (xs : Rows α) (ys : Rows β) :=
  ∀ s, score (indicator left s) xs = score (indicator right s) ys

/-- Stable first match in the right list, with exact state comparison count.
The list in the result is the original list with just that occurrence removed. -/
def probe (right : β → σ) (s : σ) : Rows β → Option (Cell β × Rows β) × Nat
  | [] => (none, 0)
  | y :: ys =>
    if right y.value = s then (some (y,ys), 1)
    else
      let p := probe right s ys
      (p.1.map (fun z => (z.1, y :: z.2)), p.2 + 1)

/-- Retain only a positive remainder at the front. -/
def spend (x : Cell α) (xs : Rows α) (m : Nat) : Rows α :=
  if x.mass ≤ m then xs else ⟨x.value,x.mass - m⟩ :: xs

/-- A round tries to process one left row, a test compares two states.
Peak tracks the largest mass entering a successful subtraction on either side. -/
structure Trace (α : Type) where
  rows : Rows α
  rounds : Nat
  tests : Nat
  peak : Nat
  deriving Repr, DecidableEq

/-- The fuel counts rounds, not units of weight. An unmatched row stops the
procedure. Under the equal-state-mass invariant, a match always exists. -/
def run (left : α → σ) (right : β → σ) : Nat → Rows α → Rows β → Trace (α × β)
  | 0, _, _ => ⟨[],0,0,0⟩
  | _+1, [], _ => ⟨[],0,0,0⟩
  | n+1, x :: xs, ys =>
    match probe right (left x.value) ys with
    | (none,k) => ⟨[],1,k,0⟩
    | (some (y,zs),k) =>
      let m := min x.mass y.mass
      let tail := run left right n (spend x xs m) (spend y zs m)
      ⟨⟨(x.value,y.value),m⟩ :: tail.rows, tail.rounds+1, tail.tests+k,
        max (max x.mass y.mass) tail.peak⟩

def greedy (left : α → σ) (right : β → σ) (xs : Rows α) (ys : Rows β) :=
  run left right (xs.length + ys.length) xs ys

@[simp] theorem score_nil (f : α → Nat) : score f [] = 0 := rfl

@[simp] theorem score_cons (f : α → Nat) (x : Cell α) (xs : Rows α) :
    score f (x :: xs) = x.mass * f x.value + score f xs := rfl

@[simp] theorem total_nil : total (α := α) [] = 0 := rfl

@[simp] theorem total_cons (x : Cell α) (xs : Rows α) :
    total (x :: xs) = x.mass + total xs := by simp [total]

theorem score_append (f : α → Nat) (xs ys : Rows α) :
    score f (xs ++ ys) = score f xs + score f ys := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

theorem mass_le_total {xs : Rows α} {x : Cell α} (h : x ∈ xs) :
    x.mass ≤ total xs := by
  induction xs with
  | nil => simp at h
  | cons z zs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl | hi
    · omega
    have := ih hi
    omega

/-- When the target has positive mass this search succeeds. Its decomposition
certifies the first-match tie breaking, the exact work and the remaining rows. -/
theorem probe_found {right : β → σ} {s : σ} {ys : Rows β}
    (h : 0 < score (indicator right s) ys) :
    ∃ (a : Rows β) (y : Cell β) (b : Rows β), ys = a ++ y :: b ∧
      right y.value = s ∧ (∀ z ∈ a, right z.value ≠ s) ∧
      probe right s ys = (some (y, a ++ b), a.length + 1) := by
  induction ys with
  | nil => simp at h
  | cons z zs ih =>
    by_cases he : right z.value = s
    · exact ⟨[],z,zs,rfl,he,by simp,by simp [probe,he]⟩
    have hh : 0 < score (indicator right s) zs := by simpa [indicator,he] using h
    obtain ⟨a,y,b,ha,hy,hz,hp⟩ := ih hh
    refine ⟨z :: a,y,b,by rw [ha]; rfl,hy,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact he
      exact hz u hm
    simp [probe,he,hp]

theorem probe_tests (right : β → σ) (s : σ) (ys : Rows β) :
    (probe right s ys).2 ≤ ys.length := by
  induction ys with
  | nil => simp [probe]
  | cons z zs ih =>
    rw [probe]
    split
    · simp
    simpa using ih

theorem probe_length {right : β → σ} {s : σ} {ys zs : Rows β} {y : Cell β} {k : Nat}
    (hp : probe right s ys = (some (y,zs),k)) :
    zs.length + 1 = ys.length := by
  induction ys generalizing zs k with
  | nil => simp [probe] at hp
  | cons z us ih =>
    rw [probe] at hp
    split at hp
    · simp only [Prod.mk.injEq,Option.some.injEq] at hp
      rw [← hp.1.2]
      simp
    cases hr : probe right s us with
    | mk p l =>
      rw [hr] at hp
      cases p with
      | none => simp at hp
      | some t =>
        obtain ⟨w,ws⟩ := t
        simp only [Option.map,Prod.mk.injEq,Option.some.injEq] at hp
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hp
        simp [ih hr]

theorem spend_length (x : Cell α) (xs : Rows α) (m : Nat) :
    (spend x xs m).length ≤ xs.length + 1 := by
  unfold spend
  split <;> simp

theorem consume_length (x : Cell α) (xs : Rows α) (y : Cell β) (ys : Rows β) :
    (spend x xs (min x.mass y.mass)).length +
      (spend y ys (min x.mass y.mass)).length ≤ xs.length + ys.length + 1 := by
  unfold spend
  split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem score_spend {x : Cell α} (xs : Rows α) {m : Nat} (hm : m ≤ x.mass) (f : α → Nat) :
    m * f x.value + score f (spend x xs m) = score f (x :: xs) := by
  unfold spend
  split
  · have : m = x.mass := by omega
    simp [this]
  rw [score_cons,score_cons,← Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hm]

theorem spend_origin {x z : Cell α} {xs : Rows α} {m : Nat}
    (hz : z ∈ spend x xs m) : (z.value = x.value ∧ 0 < z.mass) ∨ z ∈ xs := by
  unfold spend at hz
  split at hz
  · exact .inr hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact .inl ⟨rfl,by simp;omega⟩
  exact .inr h

theorem spend_positive {x : Cell α} {xs : Rows α} (h : Positive xs) (m : Nat) :
    Positive (spend x xs m) := by
  intro z hz
  exact (spend_origin hz).elim And.right (h z)

theorem spend_from {x : Cell α} {xs : Rows α} {m : Nat} {a : α}
    (h : fromRows (spend x xs m) a) : fromRows (x :: xs) a := by
  obtain ⟨z,hz,rfl⟩ := h
  rcases spend_origin hz with h|h
  · exact ⟨x,by simp,h.1.symm⟩
  exact ⟨z,List.mem_cons_of_mem _ h,rfl⟩

end Poly.Coupling
