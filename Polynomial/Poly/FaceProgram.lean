import Poly.Face

/-!
A deterministic adaptive reduction to Boolean feasibility queries.
At each query the new constraint is consed onto the current list. Failure
drops just that constraint, success retains it for all later stages.
The resource bound holds along every branch, even for incorrect answers.
-/
namespace Poly.Face
variable {V : Type}

abbrev Rows (V : Type) := List (Goal V × ℕ)
abbrev Test (V : Type) := Rows V → Bool

inductive Program (V : Type) where
  | done (rows : Rows V)
  | ask (rows : Rows V) (next : Bool → Program V)

def Program.eval (test : Test V) : Program V → Rows V
  | .done rows => rows
  | .ask rows next => (next (test rows)).eval test

def Program.calls (test : Test V) : Program V → ℕ
  | .done _ => 0
  | .ask rows next => (next (test rows)).calls test + 1

/-- All queries and outputs have at most `count` rows and right sides bounded by `size`. -/
def Small (count size : ℕ) (rows : Rows V) : Prop :=
  rows.length ≤ count ∧ ∀ p ∈ rows, p.2 ≤ size

def Program.Safe (count size : ℕ) : Program V → Prop
  | .done rows => Small count size rows
  | .ask rows next => Small count size rows ∧ ∀ b, (next b).Safe count size

def scan (g : Goal V) (rows : Rows V) (k : ℕ → Program V) : List ℕ → Program V
  | [] => k 0
  | a :: rest => .ask ((g,a)::rows) (fun b => if b then k a else scan g rows k rest)

def cap (M : ℕ) : Goal V → ℕ
  | .deviation | .mass => M
  | .zero _ => 1
  | .entry _ => 2

def program (M : ℕ) : List (Goal V) → Rows V → Program V
  | [], rows => .done rows
  | g :: gs, rows =>
      scan g rows (fun a => program M gs ((g,a)::rows)) (List.range (cap M g + 1))

def limit (n : ℕ) (D : List (V × V)) : ℕ := D.length + 2 * n

def plan (n : ℕ) (D : List (V × V)) := program (limit n D) (stages D) []

def read [DecidableEq V] (g : Goal V) : Rows V → ℕ
  | [] => 0
  | (j,a) :: rest => if g = j then a else read g rest

def decode [DecidableEq V] (rows : Rows V) (i j : V) : ℚ := (read (.entry (i,j)) rows : ℚ) / 2

def select [DecidableEq V] (n : ℕ) (D : List (V × V)) (test : Test V) :=
  decode ((plan n D).eval test)

variable {g : Goal V} {rows : Rows V} {k : ℕ → Program V} {M count size : ℕ}

theorem scan_calls (test : Test V) (h : ∀ a, (k a).calls test ≤ M)
    (ns : List ℕ) : (scan g rows k ns).calls test ≤ M + ns.length := by
  induction ns with
  | nil => exact h 0
  | cons a ns ih =>
    rw [scan, Program.calls,List.length_cons]
    split
    · have := h a; omega
    · omega

theorem program_calls (test : Test V) (gs : List (Goal V)) (rows : Rows V) :
    (program M gs rows).calls test ≤ (gs.map fun g => cap M g + 1).sum := by
  induction gs generalizing rows with
  | nil => simp [program,Program.calls]
  | cons g gs ih =>
    rw [program,List.map_cons,List.sum_cons]
    refine (scan_calls test (fun a => ih ((g,a)::rows)) _).trans ?_
    simp [add_comm]

theorem select_cost (test : Test V) (n : ℕ) (D : List (V × V)) :
    (plan n D).calls test ≤ 7 * D.length + 4 * n + 2 := by
  refine (program_calls test (stages D) []).trans ?_
  simp [stages,cap,limit,List.map_map,Function.comp_def,List.map_const']
  omega

theorem scan_safe {ns : List ℕ} (bounds : ∀ a ∈ ns, a ≤ size)
    (hr : ∀ a ≤ size, Small count size ((g,a)::rows))
    (hk : ∀ a ≤ size, (k a).Safe count size) :
    (scan g rows k ns).Safe count size := by
  induction ns with
  | nil => exact hk 0 (Nat.zero_le _)
  | cons a ns ih =>
    have ha := bounds a (.head _)
    rw [scan,Program.Safe]
    refine ⟨hr a ha,fun b => ?_⟩
    split
    · exact hk _ ha
    · exact ih (fun j hj => bounds j (.tail _ hj))

theorem program_safe (gs : List (Goal V)) (rows : Rows V)
    (hM : M ≤ size) (h2 : 2 ≤ size)
    (hlen : rows.length + gs.length ≤ count) (hr : ∀ p ∈ rows, p.2 ≤ size) :
    (program M gs rows).Safe count size := by
  induction gs generalizing rows with
  | nil => exact ⟨hlen, hr⟩
  | cons g gs ih =>
    have hl (a) : ((g,a)::rows).length + gs.length ≤ count := by
      simp only [List.length_cons] at *; omega
    have hs (a : ℕ) (ha : a ≤ size) : ∀ p ∈ ((g,a)::rows), p.2 ≤ size := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ha
      · exact hr p hp
    rw [program]
    refine scan_safe ?_ (fun a ha => ⟨(Nat.le_add_right _ _).trans (hl a),hs a ha⟩)
      (fun a ha => ih _ (hl a) (hs a ha))
    intro a ha
    have hb : a ≤ cap M g := Nat.le_of_lt_succ (List.mem_range.mp ha)
    exact hb.trans (by cases g <;> simp [cap] <;> omega)

theorem select_size (n : ℕ) (D : List (V × V)) :
    (plan n D).Safe (2 * D.length + 2) (D.length + 2 * n + 2) := by
  apply program_safe
  · unfold limit; omega
  · omega
  · simp [stages]; omega
  · simp

end Poly.Face
