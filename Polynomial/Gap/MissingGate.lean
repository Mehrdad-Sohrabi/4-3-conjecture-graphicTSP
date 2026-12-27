import Gap.MissingSites

/-! # Two-site gate and additive charges

When the remaining exterior parity is concentrated at two sites, a
strict terminal pair pays for both exits. A protected first exit is
already attached, so its four thirds are omitted from the physical
account. At recursive leaves the allowances add by disjointness.
-/

namespace Gap.Missing
open Finset Circle
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G : SimpleGraph V}
variable {s t : V} {p : I → ℝ} {c o : V → V → ℕ} {g x y : I → Bool}

/-- Copies actually made at the first site, excluding a protected proxy. -/
def first (prepaid h r : Bool) : ℕ := if prepaid then 0 else firstExit h r

def used (prepaid h r : Bool) : ℕ := first prepaid h r + r.toNat

theorem used_spec (prepaid h r : Bool) :
    (prepaid = true ∨ 0 < used prepaid h r) ∧
    (first prepaid h r + (if prepaid then h.toNat else 0)) % 2 = h.toNat ∧
    r.toNat % 2 = r.toNat := by
  cases prepaid <;> cases h <;> cases r <;> decide

theorem mean_used (prepaid : Bool) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hy : Marginal p y (2/3)) (x : I → Bool) :
    (∑ i, p i * (3 * (used prepaid (x i) (y i) : ℝ))) ≤
      6 - (if prepaid then 4 else 0) := by
  cases prepaid
  · have he : (∑ i, p i * (3 * (used false (x i) (y i) : ℝ))) ≤ ∑ i, p i * 6 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i)
      have h : (used false (x i) (y i) : ℝ) ≤ 2 := by
        exact_mod_cast (show used false (x i) (y i) ≤ 2 from (exit_bits _ _).2.2.2)
      linarith
    simpa [← sum_mul,hs] using he
  · simp only [used,first,ite_true,zero_add,show ∀ a b : ℝ, a * (3 * b) = 3 * (a * b)
      from fun _ _ => by ring,← mul_sum,marginal_real hy]
    norm_num

def state (c o : V → V → ℕ) (g : Bool) := if g then o else c

/-- The given boundary count includes the stem bit at a prepaid site.
Its parity is prescribed by the gate. -/
theorem gate_state (hc : Tour G c) (ho : OpenTour G s t o) (b : Bool) (m : V → ℕ)
    (hm : ∀ v, Odd (m v) ↔ b = true ∧ (v = s ∨ v = t)) :
    (∀ i j, state c o b i j = state c o b j i) ∧
    (∀ i j, ¬ G.Adj i j → state c o b i j = 0) ∧
    (∀ v, Even (deg (state c o b) v + m v)) ∧
    (∀ T, T.Nonempty → T ≠ univ → 0 < cut (state c o b) T) := by
  cases b
  · refine ⟨hc.symm,hc.supp,?_,hc.conn⟩
    intro v
    exact (hc.even v).add (Nat.not_odd_iff_even.mp (by simp [hm]))
  · refine ⟨ho.symm,ho.supp,?_,ho.conn⟩
    intro v
    rw [Nat.even_add,← Nat.not_odd_iff_even,← Nat.not_odd_iff_even]
    simp [state,ho.odd,hm]

omit [DecidableEq V] in
/-- The strict two-terminal inequality and the gate bit suffice for
the full member price, with no independence assumption. -/
theorem gate_cost (prepaid : Bool) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hg : Marginal p g (2/3)) (hy : Marginal p y (2/3)) (x : I → Bool)
    (hstrict : length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6) :
    (∑ i, p i * (3 * (length (state c o (g i)) + used prepaid (x i) (y i)))) ≤
      4 * (Fintype.card V : ℝ) - (if prepaid then 4 else 0) := by
  have hmean : (∑ i, p i * (3 * length (state c o (g i)))) =
      length c + 2 * length o := by
    have he : length c + 2 * length o = (∑ i, p i) * (3 * length c) +
        (∑ i, if g i then p i else 0) * (3 * (length o - length c)) := by
      unfold Marginal at hg
      rw [hs,hg]; ring
    rw [he,sum_mul,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases hi : g i <;> simp [state]; ring
  simp only [mul_add,sum_add_distrib,hmean]
  linarith [mean_used prepaid hp hs hy x]

omit [Fintype V] in
/-- A charge at most once per designated physical vertex survives
partition and recursion. The subpieces can have different root credits. -/
theorem combine {K : Type} [Fintype K] (S H R : K → Finset V) (D : Finset V)
    (hS : (↑(univ : Finset K) : Set K).PairwiseDisjoint S)
    (hH : (↑(univ : Finset K) : Set K).PairwiseDisjoint H)
    (hD : ∀ k, H k ⊆ D) (cost : K → ℝ)
    (hc : ∀ k, cost k ≤ 4 * ((S k).card : ℝ) + 2 * (H k).card - 4 * (R k).card) :
    (∑ k, cost k) ≤ 4 * ((univ.biUnion S).card : ℝ) + 2 * D.card -
      4 * ∑ k, ((R k).card : ℝ) := by
  have hd : univ.biUnion H ⊆ D := by
    intro v hv
    obtain ⟨k,_,h⟩ := mem_biUnion.mp hv
    exact hD k h
  have hh : (∑ k, ((H k).card : ℝ)) ≤ D.card := by
    rw [← Nat.cast_sum,← card_biUnion hH]
    exact_mod_cast card_le_card hd
  have he := sum_le_sum (s := univ) (fun k _ => hc k)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at he
  rw [card_biUnion hS,Nat.cast_sum]
  linarith

end
end Gap.Missing
