import Gap.High

/-! # The cost of eliminating high corners (Section 4)
All surviving half-edges have low endpoints. Each changed ring buys a
payment vertex. A degree-two high center could only force a forbidden
return through a *different* ring, the configuration ruled out separately.
-/
noncomputable section
namespace Gap
open Finset Slots
open scoped Classical
variable {V : Type} [Fintype V] {x z d : V → V → ℝ} {G : SimpleGraph V}

def NoObstruction (x z : V → V → ℝ) : Prop :=
  ∀ w u v, 3 ≤ deg x w → deg x u < 3 → deg x v < 3 →
    (neigh (halves z) w).Nonempty → z w u = 1 → z w v = 1 →
    (halves z).Adj u v → (halves z).Reachable w u

namespace Change
variable (hz : HalfOptimal x z) (hn : Unsplit z) (hd : Change x (halves z) d)

include hz hd
theorem unit_iff (i j : V) : (ones (z + d)).Adj i j ↔ z i j + d i j = 1 := by
  refine ⟨fun h => h.2.1,fun h => ⟨?_,h,?_⟩⟩
  · rintro rfl
    rw [hz.diagonal,hd.supp i i (by simp)] at h
    norm_num at h
  · change z j i + d j i = 1
    rw [hz.symm,hd.symm,h]

theorem unit_cases {i j : V} (h : (ones (z + d)).Adj i j) :
    (z i j = 1 ∧ d i j = 0) ∨ (z i j = 1/2 ∧ d i j = 1/2) := by
  have he := (unit_iff hz hd i j).mp h
  by_cases h0 : d i j = 0
  · exact Or.inl ⟨by linarith,h0⟩
  · have hf := hz.half_adj.mp (by_contra (fun h => h0 (hd.supp i j h)))
    exact Or.inr ⟨hf,by linarith⟩

theorem expansion (i j : V) :
    z i j + d i j = (if (ones (z + d)).Adj i j then (1 : ℝ) else 0) +
      (if (rest _ _ hd).Adj i j then 1/2 else 0) := by
  have hrest : (rest _ _ hd).Adj i j ↔ z i j = 1/2 ∧ d i j = 0 :=
    and_congr hz.half_adj Iff.rfl
  simp only [hrest,unit_iff hz hd]
  by_cases h : z i j = 1/2
  · rcases hd.entries i j with h'|h'|h' <;> norm_num [h,h']
  · have he := hd.supp i j (mt hz.half_adj.mp h)
    rcases hz.entries i j with h0|h0|h0
    · norm_num [he,h0]
    · exact (h h0).elim
    · norm_num [he,h0]

include hn
theorem degree_formula (i : V) :
    deg z i + deg d i - 2 = ((neigh (ones (z+d)) i).card : ℝ) - capacity (rest _ _ hd) i := by
  let U := ones (z + d)
  let F := rest _ _ hd
  have eq : deg z i + deg d i =
      ((neigh U i).card : ℝ) + (neigh F i).card * (1/2 : ℝ) := by
    unfold deg
    rw [← sum_add_distrib]
    simp_rw [expansion hz hd]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,sum_const]
    simp [U,F,neigh]
  have cycles : Rings (halves z) (halves z) := ⟨le_rfl,hz.cycles hn,hz.rings_rigid hn⟩
  have degs := (hd.remaining cycles).degrees i
  change deg z i + deg d i - 2 = ((neigh U i).card : ℝ) - capacity F i
  change (neigh F i).card = 0 ∨ (neigh F i).card = 2 at degs
  rw [eq]
  unfold capacity
  rcases degs with h|h
  · simp [card_eq_zero.mp h]
  · have hne := card_pos.mp (show 0 < (neigh F i).card by omega)
    rw [h]
    simp [hne]
    ring

theorem no_two_raises (i j k : V) (hne : j ≠ k)
    (h : z i j = 1/2) (h' : z i k = 1/2) :
    d i j + d i k ≤ 0 := by
  have hf (i j : V) (h : ¬ Frac (z i j)) := hd.supp i j (mt hz.frac_adj.mp h)
  have he : ({j,k} : Finset V) = fracRow z i := by
    apply eq_of_subset_of_card_le
    · refine insert_subset (mem_fracRow.mpr ?_) (singleton_subset_iff.mpr (mem_fracRow.mpr ?_))
      · rw [h]; norm_num [Frac]
      · rw [h']; norm_num [Frac]
    · rw [card_pair hne]
      exact hn i
  have hl : deg d i ≤ 0 := by rcases hd.degrees i with he|⟨he,_⟩ <;> linarith
  rwa [Incidence.restrict_row hf,← he,sum_pair hne] at hl

theorem no_unit_triangle (i j k : V) (ij : (ones (z+d)).Adj i j)
    (jk : (ones (z+d)).Adj j k) (ki : (ones (z+d)).Adj k i)
    (hi : deg x i < 3) (hj : deg x j < 3) (hk : deg x k < 3) : False := by
  have ht := hz.tri _ _ _ ij.ne ki.ne.symm jk.ne hi hj hk
  have two (a b c : V) (hne : b ≠ c) (hab : z a b = 1/2) (hac : z c a = 1/2) :
      d a b + d c a ≤ 0 := by
    rw [hd.symm c a]
    exact no_two_raises hz hn hd a b c hne hab ((hz.symm _ _).trans hac)
  rcases unit_cases hz hd ij with ⟨h1,d1⟩|⟨h1,d1⟩ <;>
    rcases unit_cases hz hd jk with ⟨h2,d2⟩|⟨h2,d2⟩ <;>
      rcases unit_cases hz hd ki with ⟨h3,d3⟩|⟨h3,d3⟩ <;>
        first | linarith | linarith [two i j k jk.ne h1 h3] |
          linarith [two j k i ki.ne h2 h1] | linarith [two k i j ij.ne h3 h2]

theorem corner_cap {i j : V} (h : (rest _ _ hd).Adj i j) :
    (neigh (ones (z+d)) i).card ≤ 1 := by
  have hi := (hd.active i j h.1).mp h.2 i .rfl
  have hj := (hd.active i j h.1).mp h.2 j h.1.reachable
  have hu := hz.low_degree h.1.ne hi hj (hz.frac_adj.mp h.1).1
  have he := degree_formula hz hn hd i
  have hne : (neigh (rest _ _ hd) i).Nonempty := ⟨j,mem_neigh.mpr h⟩
  have hz' : deg d i = 0 := by simp [deg,hd.untouched h.1 h.2]
  simp only [capacity,hne,ite_true,Nat.cast_one] at he
  exact_mod_cast (show ((neigh (ones (z+d)) i).card : ℝ) ≤ 1 by linarith)

theorem safe (ho : NoObstruction x z) :
    SafeTwo (ones (z+d)) (rest _ _ hd) (capacity (rest _ _ hd)) := by
  intro w hw hu i hi j hj hij
  have hi' := mem_neigh.mp hi
  have hj' := mem_neigh.mp hj
  have hi0 := hd.untouched hij.1 hij.2 w
  have hj0 := hd.untouched hij.symm.1 hij.symm.2 w
  have hwi := (unit_iff hz hd w i).mp hi'
  have hwj := (unit_iff hz hd w j).mp hj'
  rw [hd.symm w i,hi0,add_zero] at hwi
  rw [hd.symm w j,hj0,add_zero] at hwj
  have hlow := (hd.active i j hij.1).mp hij.2
  have li := hlow _ .rfl
  have lj := hlow _ hij.1.reachable
  by_cases h : deg x w < 3
  · have ht := hz.tri _ _ _ hi'.ne hj'.ne hij.1.ne h li lj
    rw [hz.symm j w] at ht
    linarith [hz.half_adj.mp hij.1]
  · have hw' := le_of_not_gt h
    have eq := degree_formula hz hn hd w
    rw [hw,hu] at eq
    have hw0 := hz.high w hw'
    have hne := ((hd.degrees w).resolve_left (by norm_num at eq; linarith)).2.2
    exact (hlow w (ho w i j hw' li lj hne hwi hwj hij.1).symm).not_ge hw'

theorem prepare [DecidableEq V] (hx : Feasible G x) (ho : NoObstruction x z) :
    ∃ A : Prepared G x, A.budget = penalty z := by
  have host {i j : V} (h : 0 < z i j) : G.Adj i j :=
    by_contra fun h' => h.ne' (hz.support i j (hx.supp i j h'))
  have hr : Rings G (halves z) :=
    ⟨fun _ _ h => host (hz.frac_adj.mp h).1,hz.cycles hn,hz.rings_rigid hn⟩
  let P := univ.filter fun i => deg d i = -1
  let U := ones (z+d)
  let F := rest _ _ hd
  have hu : U ≤ G := by
    intro i j hij
    apply host
    rcases unit_cases hz hd hij with ⟨h,_⟩|⟨h,_⟩ <;> linarith
  have hsep (i j : V) (h : U.Adj i j) (hf : F.Adj i j) : False := by
    have h1 := (unit_iff hz hd i j).mp h
    linarith [hz.half_adj.mp hf.1,hf.2]
  have hpaid (i : V) (h : (neigh U i).card = 2) (hh : 3 ≤ deg x i) : i ∈ P := by
    have hv : neigh F i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      have ht := corner_cap hz hn hd (mem_neigh.mp hj)
      exact absurd h (by change (neigh U i).card ≤ 1 at ht; omega)
    have he := degree_formula hz hn hd i
    change deg z i + deg d i - 2 = ((neigh U i).card : ℝ) - capacity F i at he
    simp [h,capacity,hv] at he
    exact mem_filter.mpr ⟨mem_univ _, ((hd.degrees i).resolve_left
      (by have := hz.high i hh; linarith)).1⟩
  refine ⟨⟨F,U,P,hd.remaining hr,hu,hsep,safe hz hn hd ho,
    fun _ _ h => corner_cap hz hn hd h,no_unit_triangle hz hn hd,hpaid⟩,?_⟩
  change (P.card : ℝ) + ∑ i, |((neigh U i).card : ℝ) - capacity F i| = penalty z
  unfold P penalty
  rw [card_filter,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := degree_formula hz hn hd i
  change deg z i + deg d i - 2 = ((neigh U i).card : ℝ) - capacity F i at he
  rw [← he]
  rcases hd.degrees i with h|⟨h,hi,_⟩
  · norm_num [h]
  · have h3 := hz.high i hi
    simp only [h,ite_true,Nat.cast_one,abs_of_nonneg (show 0 ≤ deg z i + -1 - 2 by linarith),
      abs_of_nonneg (show 0 ≤ deg z i - 2 by linarith)]
    ring

end Change
end Gap
