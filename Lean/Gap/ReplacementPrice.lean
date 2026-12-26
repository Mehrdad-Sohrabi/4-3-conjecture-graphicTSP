import Gap.Replacement

/-!
# The strict two-terminal surcharge

A virtual edge is used once with probability two thirds. Conditional on
this event use the open state, and otherwise the closed state. No
independence is required between the virtual edge and the terminal bit
of the exterior. All expected prices below are in thirds.
-/
noncomputable section
namespace Gap.Replacement
open Finset Sum
open scoped Classical
variable {V W I : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype I] {a b s t : V} {u v : W}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph (V ⊕ W)}
    {c o : W → W → ℕ} {m : I → V → V → ℕ} {p : I → ℝ} {k : I → ℕ}

def chooseState (c o : W → W → ℕ) (k : ℕ) := if k = 1 then o else c

theorem state_choice (hc : Tour H c) (ho : OpenTour H u v o) (k : ℕ) :
    State H u v (chooseState c o k) k := by
  unfold State chooseState
  split <;> assumption

/-- The expected price increases by exactly (C + 2O + 4)/3. -/
theorem mean_length (m : I → V → V → ℕ) (a b : V) (u v : W) (c o : W → W → ℕ)
    (hp : ∑ i, p i = 1) (hk : (∑ i, if k i = 1 then p i else 0) = 2/3) :
    (∑ i, p i * (3 * length (splice (m i) (chooseState c o (k i)) a b u v (k i)))) =
      (∑ i, p i * (3 * length (link (m i) a b (k i)))) + (length c + 2 * length o + 4) := by
  have he : length c + 2 * length o + 4 =
      (∑ i, p i) * (3 * (length c + 2)) +
      (∑ i, if k i = 1 then p i else 0) * (3 * (length o - length c - 1)) := by
    rw [hp,hk]
    ring
  rw [he,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [splice_length]
  by_cases h : k i = 1 <;> norm_num [first,chooseState,h] <;> ring

theorem strict_surcharge (m : I → V → V → ℕ) (a b : V) (u v : W)
    (hp : ∑ i, p i = 1) (hk : (∑ i, if k i = 1 then p i else 0) = 2/3)
    (hb : length c + 2 * length o ≤ 4 * (Fintype.card W : ℝ) - 6) :
    (∑ i, p i * (3 * length (splice (m i) (chooseState c o (k i)) a b u v (k i)))) ≤
      (∑ i, p i * (3 * length (link (m i) a b (k i)))) + (4 * (Fintype.card W : ℝ) - 2) := by
  rw [mean_length _ _ _ _ _ _ _ hp hk]
  linarith

/-- The two distinguished sites of the exterior retain their prescribed
odd set. This condition refers to the graph including the virtual label. -/
def ExteriorState (G : SimpleGraph V) (a b s t : V) (m : V → V → ℕ) (k : ℕ) (d : Bool) : Prop :=
  Outer G a b m k ∧ (d = false → ∀ i, Even (deg (link m a b k) i)) ∧
    (d = true → ∀ i, Odd (deg (link m a b k) i) ↔ i = s ∨ i = t)

/-- The strict inequality propagates from the inserted piece. The basic
two-terminal estimate suffices for the side carrying the original dummy. -/
theorem strict_reduction (hs : Sites G H K a b u v) (hc : Tour H c)
    (ho : OpenTour H u v o) (hb : length c + 2 * length o ≤ 4 * (Fintype.card W : ℝ) - 6)
    {d : I → Bool} (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hd : (∑ i, if d i then p i else 0) = 2/3)
    (hk : (∑ i, if k i = 1 then p i else 0) = 2/3)
    (he : ∀ i, ExteriorState G a b s t (m i) (k i) (d i))
    (ht : ∑ i, p i * (3 * length (link (m i) a b (k i))) ≤
      4 * ((Fintype.card V : ℝ) - 1)) :
    ∃ C O, Tour K C ∧ OpenTour K (inl s) (inl t) O ∧
      length C + 2 * length O ≤ 4 * (Fintype.card (V ⊕ W) : ℝ) - 6 := by
  let M := fun i => splice (m i) (chooseState c o (k i)) a b u v (k i)
  obtain ⟨i,j,hi,hj,hb'⟩ := Terminal.best_states p d (fun i => length (M i)) hn hp hd
  refine ⟨M i,M j,closed hs (he i).1 (state_choice hc ho _) ((he i).2.1 hi),
    opened hs (he j).1 (state_choice hc ho _) ((he j).2.2 hj),?_⟩
  apply hb'.trans
  apply (strict_surcharge m a b u v hp hk hb).trans
  rw [Fintype.card_sum,Nat.cast_add]
  linarith

end Gap.Replacement
