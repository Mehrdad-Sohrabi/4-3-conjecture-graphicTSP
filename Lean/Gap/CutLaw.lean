import Gap.Replacement
import Gap.Coupling

/-! # Section 9.1, the distributional step at a two-edge cut

The two-terminal piece can itself be random. Retain the outer labels,
the inner labels, and the two new boundary labels separately. The latter
each have single-use probability 2/3. The factor three in the accounting
turns the mean correction 4/3 into 4.
-/
noncomputable section
namespace Gap.CutLaw
open Finset Sum Coupling Replacement
open scoped Classical
variable {I J V W : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
  {K : SimpleGraph (V ⊕ W)} {a b s t : V} {u v : W}
  {p : I → ℝ} {q : J → ℝ} {k : I → ℕ} {d : J → ℕ}

def single (k : I → ℕ) (i : I) : Bool := decide (k i = 1)

abbrev Pairs (k : I → ℕ) (d : J → ℕ) := Match (single k) (single d)

def body (m : I → V → V → ℕ) (n : J → W → W → ℕ) (a b : V) (u v : W)
    (e : Pairs k d) := splice (m e.val.1) (n e.val.2) a b u v (k e.val.1)

omit [Fintype I] [Fintype J] in
theorem state (hs : Sites G H K a b u v) {m : I → V → V → ℕ} {n : J → W → W → ℕ}
    (hm : ∀ i, Outer G a b (m i) (k i)) (hn : ∀ j, State H u v (n j) (d j))
    (bit : I → Bool)
    (hout : ∀ i, (if bit i then (∀ w, Odd (deg (link (m i) a b (k i)) w) ↔ w = s ∨ w = t)
      else (∀ w, Even (deg (link (m i) a b (k i)) w))))
    (e : Pairs k d) :
    if bit e.val.1 then OpenTour K (inl s) (inl t) (body m n a b u v e)
    else Tour K (body m n a b u v e) := by
  have he : k e.val.1 = 1 ↔ d e.val.2 = 1 := by
    simpa only [single,decide_eq_decide] using e.property
  have hi : State H u v (n e.val.2) (k e.val.1) := by
    simpa only [State,he] using hn e.val.2
  have ho := hout e.val.1
  split at ho
  · rename_i h
    rw [ite_eq_left h]
    exact opened hs (hm _) hi ho
  · rename_i h
    rw [ite_eq_right h]
    exact closed hs (hm _) hi ho

structure Law (p : I → ℝ) (k : I → ℕ) : Prop where
  pos : ∀ i, 0 ≤ p i
  one : ∑ i, p i = 1
  prob : (∑ i, if single k i then p i else 0) = 2 / 3

variable (hp : Law p k) (hq : Law q d)
include hp hq

theorem aligned : ∀ z, mass p (single k) z = mass q (single d) z :=
  binary hp.one hq.one hp.prob hq.prob

theorem both :
    let w := law p q (single k) (single d)
    (∀ e, 0 ≤ w e) ∧ (∑ e, w e = 1) ∧
    (∑ e : Pairs k d, if first (k e.val.1) = 1 then w e else 0) = 2 / 3 ∧
    (∑ e : Pairs k d, if k e.val.1 = 1 then w e else 0) = 2 / 3 ∧
    (∀ f : I → Bool, (∑ e : Pairs k d, if f e.val.1 then w e else 0) =
      ∑ i, if f i then p i else 0) ∧
    (∀ g : J → Bool, (∑ e : Pairs k d, if g e.val.2 then w e else 0) =
      ∑ j, if g j then q j else 0) := by
  have h := aligned hp hq
  have hf := (event_left hp.pos h (single k)).trans hp.prob
  refine ⟨nonneg hp.pos hq.pos,one hp.pos hp.one h,?_,?_,event_left hp.pos h,event_right hq.pos h⟩
  · simpa only [first_single,single,decide_eq_true_eq] using hf
  · simpa only [single,decide_eq_true_eq] using hf

omit hq in
theorem correction : ∑ i, p i * (3 * (first (k i) : ℝ)) = 4 := by
  have he : ∑ i, p i * (3 * (first (k i) : ℝ)) =
      (∑ i, p i) * 6 - (∑ i, if single k i then p i else 0) * 3 := by
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : k i = 1 <;> norm_num [first,single,h]; ring
  rw [he,hp.one,hp.prob]
  norm_num

theorem price (m : I → V → V → ℕ) (n : J → W → W → ℕ) (a b : V) (u v : W)
    :
    (∑ e : Pairs k d, law p q (single k) (single d) e *
      (3 * length (body m n a b u v e))) =
    (∑ i, p i * (3 * length (link (m i) a b (k i)))) + (∑ j, q j * (3 * length (n j))) + 4 := by
  have h := aligned hp hq
  simp only [body,splice_length,mul_add,sum_add_distrib]
  rw [left hp.pos h (fun i => 3 * length (link (m i) a b (k i))),
    right hq.pos h (fun j => 3 * length (n j)),
    left hp.pos h (fun i => 3 * (first (k i) : ℝ)),correction hp]

/-- A two-edge cut preserves either side's strict saving, without
requiring a deterministic choice of the inner states. -/
theorem two_terminal (hs : Sites G H K a b u v) {m : I → V → V → ℕ} {n : J → W → W → ℕ}
    (hm : ∀ i, Outer G a b (m i) (k i)) (hn : ∀ j, State H u v (n j) (d j))
    (bit : I → Bool) (hb : (∑ i, if bit i then p i else 0) = 2 / 3)
    (hout : ∀ i, (if bit i then (∀ w, Odd (deg (link (m i) a b (k i)) w) ↔ w = s ∨ w = t)
      else (∀ w, Even (deg (link (m i) a b (k i)) w))))
    {x y : ℝ}
    (hc : (∑ i, p i * (3 * length (link (m i) a b (k i)))) ≤
      4 * ((Fintype.card V : ℝ) - 1) - x)
    (hi : (∑ j, q j * (3 * length (n j))) ≤ 4 * ((Fintype.card W : ℝ) - 1) - y) :
    ∃ c o, Tour K c ∧ OpenTour K (inl s) (inl t) o ∧
      length c + 2 * length o ≤ 4 * ((Fintype.card (V ⊕ W) : ℝ) - 1) - (x + y) := by
  let w := law p q (single k) (single d)
  have h := aligned hp hq
  obtain ⟨c,o,h0,h1,hle⟩ := Terminal.best_states w (fun e => bit e.val.1)
    (fun e => length (body m n a b u v e)) (nonneg hp.pos hq.pos)
    (one hp.pos hp.one h) ((event_left hp.pos h bit).trans hb)
  refine ⟨body m n a b u v c,body m n a b u v o,?_,?_,?_⟩
  · have hh := state hs hm hn bit hout c
    rw [h0,ite_eq_right (by decide : ¬false = true)] at hh
    exact hh
  · have hh := state hs hm hn bit hout o
    rw [h1,ite_eq_left rfl] at hh
    exact hh
  · unfold w at hle
    rw [price hp hq] at hle
    rw [Fintype.card_sum,Nat.cast_add]
    linarith

end Gap.CutLaw
