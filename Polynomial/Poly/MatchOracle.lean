import Poly.MatchCore

/-! # Oracle interface for the short-list algorithm

Only the matching and separation calls are external. Matching optimality
is used through a dual certificate with arbitrary vertex prices and
nonnegative prices on other odd cuts. -/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
variable [Fintype E] {x : Point E} {H : System E} {M C : Finset E}

structure Oracle (E : Type) where
  solve : (E → ℕ) → Finset E
  sep : Point E → Option (Finset E)

structure Run (A : Type) where
  out : A
  weighted : ℕ
  separated : ℕ

abbrev Dual (E : Type) := List (Finset E × ℚ)

def load (π : Dual E) (e : E) : ℚ :=
  (π.map fun p => if e ∈ p.1 then p.2 else 0).sum

def score (w : E → ℕ) (r : E → ℚ) : ℚ := ∑ e, r e * (w e : ℚ)

structure Certificate (H : System E) (w : E → ℕ) (M : Finset E) (π : Dual E) : Prop where
  valid : ∀ p ∈ π, H.star p.1 ∨ (H.odd p.1 ∧ 0 ≤ p.2)
  bound : ∀ e, load π e ≤ w e
  exact_cost : score w (bit M) = (π.map Prod.snd).sum

/-- A minimum odd-cut routine may omit the minimizing row if its slack
is nonnegative. It is called only with nonnegative capacities. -/
def SepSpec (H : System E) (x : Point E) : Option (Finset E) → Prop
  | none => Pass H x
  | some C => H.odd C ∧ slack x C < 0 ∧ ∀ S, H.odd S → slack x C ≤ slack x S

structure Correct (H : System E) (O : Oracle E) : Prop where
  solver : ∀ w, Perfect H (O.solve w) ∧ ∃ π, Certificate H w (O.solve w) π
  sep : ∀ x, (∀ e, 0 ≤ x.r e) → SepSpec H x (O.sep x)

theorem dual_lower (hx : Feasible H x) (π : Dual E)
    (hv : ∀ p ∈ π, H.star p.1 ∨ (H.odd p.1 ∧ 0 ≤ p.2)) :
    x.mass * (π.map Prod.snd).sum ≤ ∑ e, x.r e * load π e := by
  induction π with
  | nil => simp [load]
  | cons p π ih =>
    have hp : x.mass * p.2 ≤ row p.1 x.r * p.2 := by
      rcases hv p (by simp) with h|⟨h,hp⟩
      · rw [hx.star _ h]
      exact mul_le_mul_of_nonneg_right (hx.odd _ h) hp
    have h := ih (fun z hz => hv z (by simp [hz]))
    have hrow : ∑ e, x.r e * (if e ∈ p.1 then p.2 else 0) = row p.1 x.r * p.2 := by
      simp [row,mul_ite,sum_mul]
    simp only [load,List.map_cons,List.sum_cons,mul_add,sum_add_distrib,hrow]
    exact add_le_add hp h

theorem Certificate.weak {w : E → ℕ} {π : Dual E} (h : Certificate H w M π)
    (hx : Feasible H x) : x.mass * score w (bit M) ≤ score w x.r := by
  rw [h.exact_cost]
  exact (dual_lower hx _ h.valid).trans
    (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h.bound e) (hx.pos e))

/-- Unit penalty per zero edge and per occurrence in a required row. -/
def costs (x : Point E) : List (Finset E) → (E → ℕ)
  | [] => fun e => if x.r e = 0 then 1 else 0
  | C :: R => fun e => (if e ∈ C then 1 else 0) + costs x R e

omit [Fintype E] in
theorem costs_bound (x : Point E) (R : List (Finset E)) (e : E) :
    costs x R e ≤ R.length + 1 := by
  induction R with
  | nil => simp only [costs,List.length_nil]; split <;> omega
  | cons C R ih => simp only [costs,List.length_cons]; split <;> omega

theorem score_cons (x : Point E) (C : Finset E) (R : List (Finset E)) (r : E → ℚ) :
    score (costs x (C::R)) r = row C r + score (costs x R) r := by
  simp [score,costs,Nat.cast_ite,mul_add,sum_add_distrib,mul_ite,row]

def Required (H : System E) (x : Point E) (R : List (Finset E)) : Prop :=
  ∀ C ∈ R, H.odd C ∧ slack x C = 0

theorem req_score {R : List (Finset E)} (hr : Required H x R) :
    score (costs x R) x.r = x.mass * R.length := by
  induction R with
  | nil =>
    simp only [score,costs,List.length_nil,Nat.cast_zero,mul_zero]
    apply sum_eq_zero
    intro e _
    split <;> simp_all
  | cons C R ih =>
    have h := sub_eq_zero.mp (hr C (by simp)).2
    rw [score_cons, h, ih (fun S hs => hr S (by simp [hs])),List.length_cons]
    push_cast
    ring

theorem min_score (hm : Perfect H M) {R : List (Finset E)} (hr : Required H x R) :
    (R.length : ℚ) ≤ score (costs x R) (bit M) := by
  induction R with
  | nil =>
    simp only [score,List.length_nil,Nat.cast_zero]
    exact sum_nonneg fun e _ => mul_nonneg (by unfold bit; split <;> norm_num) (by positivity)
  | cons C R ih =>
    have h : (1:ℚ) ≤ hits M C := by exact_mod_cast hm.odd C (hr C (by simp)).1
    rw [score_cons,row_bit,List.length_cons]
    push_cast
    linarith [ih (fun S hs => hr S (by simp [hs]))]

theorem equal_score (hx : Feasible H x) (hm : Perfect H M) {R : List (Finset E)}
    (hr : Required H x R) (hc : score (costs x R) (bit M) ≤ R.length) :
    Supported x M ∧ ∀ C ∈ R, hits M C = 1 := by
  induction R with
  | nil =>
    refine ⟨?_,by simp⟩
    intro e he
    by_contra! h
    have hz := le_antisymm h (hx.pos e)
    have hle : bit M e * (costs x [] e : ℚ) ≤ score (costs x []) (bit M) :=
      single_le_sum (f:=fun i => bit M i * (costs x [] i : ℚ))
        (fun i _ => mul_nonneg (by unfold bit; split <;> norm_num) (by positivity)) (mem_univ e)
    have := hle.trans hc
    norm_num [costs,hz,bit,he] at this
  | cons C R ih =>
    have hr' : Required H x R := fun S hs => hr S (by simp [hs])
    have h : (1:ℚ) ≤ hits M C := by exact_mod_cast hm.odd C (hr C (by simp)).1
    rw [score_cons,row_bit,List.length_cons] at hc
    push_cast at hc
    obtain ⟨hs,he⟩ := ih hr' (by linarith)
    refine ⟨hs,?_⟩
    intro S hS
    rcases List.mem_cons.mp hS with rfl|hh
    · exact_mod_cast (show (hits M S : ℚ) = 1 by linarith [min_score hm hr'])
    exact he S hh

theorem solve_required {O : Oracle E} (ho : Correct H O) (hx : Feasible H x)
    (hp : 0 < x.mass) {R : List (Finset E)} (hr : Required H x R) :
    let M := O.solve (costs x R)
    Perfect H M ∧ Supported x M ∧ ∀ C ∈ R, hits M C = 1 := by
  obtain ⟨hm,π,hπ⟩ := ho.solver (costs x R)
  have h := hπ.weak hx
  rw [req_score hr] at h
  exact ⟨hm,equal_score hx hm hr (le_of_mul_le_mul_left h hp)⟩

end Poly.Matching
