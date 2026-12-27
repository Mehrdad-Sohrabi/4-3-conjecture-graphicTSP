import Gap.Triples

/-!
# Integral degrees and half-integral coordinates in the penalty LP

The rank count pairs all fractional incidences. Subtracting one half
on each fractional entry gives a homogeneous solution. Rigidity forces
that solution to vanish. There are at most two pairs at a vertex. If
two occur, one of them comes from a tight low triangle with a unit base.
-/

namespace Gap

open Finset Incidence
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z : V → V → ℝ}

/-- The conclusion up to the split graph, before the last local changes
that remove double pairs at a single original vertex. -/
structure HalfOptimal (x z : V → V → ℝ) : Prop extends PenaltyOptimal x z where
  diagonal : ∀ i, z i i = 0
  integral : ∀ i, ∃ n : ℕ, deg z i = (n : ℝ)
  half : ∀ i j, Frac (z i j) → z i j = 1 / 2
  paired : ∀ i, (rows x z i).biUnion id = fracRow z i ∧
    ∀ s ∈ rows x z i, s.card = 2 ∧ ∑ j ∈ s, z i j = 1
  atMostTwo : ∀ i, (rows x z i).card ≤ 2
  split : ∀ i, (rows x z i).card = 2 → (pairs x z i).Nonempty ∧ deg z i = 2

theorem PenaltyOptimal.halfOptimal (hz : PenaltyOptimal x z) (h0 : ∀ i, z i i = 0) :
    HalfOptimal x z := by
  have hp (i : V) := row_complete hz (all_slots hz h0 i)
  have hdeg (i : V) : deg z i = ((rows x z i).card : ℝ) + (units z i).card := by
    rw [frac_mass hz.toPenaltyFeasible, ← (hp i).1, sum_biUnion (row_disjoint hz i)]
    congr 1
    calc
      _ = ∑ _s ∈ rows x z i, (1 : ℝ) := sum_congr rfl fun s hs => ((hp i).2 s hs).2
      _ = _ := by simp
  have hs (i : V) (hi : 2 ≤ (rows x z i).card) :
      (pairs x z i).Nonempty ∧ deg z i = 2 ∧ (rows x z i).card = 2 := by
    have hpair : (pairs x z i).Nonempty := by
      by_contra! he
      unfold rows at hi
      split at hi <;> simp [he] at hi
    obtain ⟨s, hs⟩ := hpair
    obtain ⟨j,k,_,hne,_,_,li,lj,_,hf,_⟩ := (mem_filter.mp hs).2
    have hu := hz.low_degree hne li lj hf.1
    have hl : (2 : ℝ) ≤ (rows x z i).card := by exact_mod_cast hi
    have hu0 : (0 : ℝ) ≤ (units z i).card := by positivity
    have hd := hdeg i
    refine ⟨⟨s,hs⟩, by linarith, ?_⟩
    exact_mod_cast (show ((rows x z i).card : ℝ) = 2 by linarith)
  refine ⟨hz, h0, ?_, ?_, hp, ?_, ?_⟩
  · intro i
    exact ⟨(rows x z i).card + (units z i).card, by rw [Nat.cast_add, hdeg]⟩
  · let d := fun i j => if Frac (z i j) then z i j - 1/2 else 0
    have hd : d = 0 := by
      apply hz.rigid
      refine direction_of_full hz ?_ ?_ ?_ (fun i j k ht => (no_full hz h0 i j k ht).elim)
      · intro i j
        simp only [d, hz.symm i j]
      · intro i j h
        simp [d,h]
      · intro i s hsi
        obtain ⟨hc, hm⟩ := (hp i).2 s hsi
        have hsub := (row_blocks hsi).1
        calc
          _ = ∑ j ∈ s, (z i j - 1/2) := sum_congr rfl fun j hj =>
            ite_eq_left (mem_fracRow.mp (hsub hj))
          _ = 0 := by rw [sum_sub_distrib, hm, sum_const, hc]; norm_num
    intro i j h
    have he := congrFun (congrFun hd i) j
    simpa [d, h, sub_eq_zero] using he
  · intro i
    rcases lt_or_ge (rows x z i).card 2 with h | h
    · exact h.le
    · exact (hs i h).2.2.le
  · intro i hi
    exact ⟨(hs i hi.ge).1, (hs i hi.ge).2.1⟩

theorem HalfOptimal.entries (hz : HalfOptimal x z) (i j : V) :
    z i j = 0 ∨ z i j = 1 / 2 ∨ z i j = 1 := by
  rcases (hz.nonneg i j).eq_or_lt with h | h
  · exact .inl h.symm
  rcases (hz.capped i j).eq_or_lt with h' | h'
  · exact .inr (.inr h')
  · exact .inr (.inl (hz.half i j ⟨h, h'⟩))

theorem HalfOptimal.pair_rigid (hz : HalfOptimal x z) {d : V → V → ℝ}
    (hd : ∀ i j, d i j = d j i) (hf : ∀ i j, ¬ Frac (z i j) → d i j = 0)
    (hr : ∀ i, ∀ s ∈ rows x z i, ∑ j ∈ s, d i j = 0) : d = 0 :=
  hz.rigid (direction_of_full hz.toPenaltyOptimal hd hf hr
    (fun i j k ht => (no_full hz.toPenaltyOptimal hz.diagonal i j k ht).elim))

/-- Theorem 3.1 through the splitting argument, on an arbitrary capped
feasible point, including hosts with triangles. -/
theorem exists_half_optimal [DecidableEq V] {G : SimpleGraph V}
    (hn : 4 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x) :
    ∃ z, HalfOptimal x z ∧ penalty z ≤ 2 * (cost x - (Fintype.card V : ℝ)) := by
  obtain ⟨z,hz,hb⟩ := exists_penalty_optimal hn hx hc
  exact ⟨z, hz.halfOptimal (fun i => hz.support i i (hx.supp i i (by simp))), hb⟩

end
end Gap
