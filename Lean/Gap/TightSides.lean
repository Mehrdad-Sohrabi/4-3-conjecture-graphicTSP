import Gap.Laminar

/-! # Useful tight shores have at least three vertices on either side -/
noncomputable section
namespace Gap.Tight
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {x d : V → V → ℝ} {A B : Finset V} {r : V}

theorem total (x : V → V → ℝ) (S : Finset V) :
    cut x S + (∑ i ∈ S, ∑ j ∈ S, x i j) = ∑ i ∈ S, deg x i := by
  rw [cut,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_compl_add_sum _ _

theorem pair {i j : V} (h : i ≠ j) (hs : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0) :
    cut x {i,j} + 2 * x i j = deg x i + deg x j := by
  have he := total x {i,j}
  rw [sum_pair h,sum_pair h,sum_pair h,sum_pair h,hz,hz,hs j i] at he
  linarith

theorem three (hn : 2 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x)
    (hd : Direction x d) (hh : ∀ i, deg x i = 2 → deg d i = 0)
    (ha : cut x A = 2) (hb : cut d A ≠ 0) : 3 ≤ A.card := by
  have hx₀ (i) := hx.supp i i (by simp)
  have hd₀ (i) := hd.2 i i (by simp [Frac,hx₀])
  by_contra hlt
  interval_cases ht : A.card
  · rw [card_eq_zero.mp ht] at ha
    simp [cut] at ha
  · obtain ⟨i,rfl⟩ := card_eq_one.mp ht
    have hi := total x {i}
    have hi' := total d {i}
    simp only [sum_singleton,hx₀,hd₀,add_zero] at hi hi'
    exact hb (hi'.trans (hh i (hi.symm.trans ha)))
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ht
    have hp := pair hij hx.symm hx₀
    have hi := hx.two_le_deg hn i
    have hj := hx.two_le_deg hn j
    have hu := hc i j
    have he : x i j = 1 := by linarith
    have hv := hd.2 i j (by simp [Frac,he])
    have hi' := hh i (by linarith)
    have hj' := hh j (by linarith)
    exact hb (by linarith [pair hij hd.1 hd₀])

theorem Useful.sides (h : Useful x r A) (hn : 2 ≤ Fintype.card V)
    (hx : Feasible G x) (hc : Capped x) :
    3 ≤ A.card ∧ 3 ≤ Aᶜ.card := by
  obtain ⟨_,ha,d,hd,hh,hb⟩ := h
  exact ⟨three hn hx hc hd hh ha hb,three hn hx hc hd hh
    ((complement hx.symm A).trans ha) (by rwa [complement hd.1])⟩

theorem Useful.fractional (h : Useful x r A) :
    ∃ i ∈ A, ∃ j ∉ A, Frac (x i j) := by
  obtain ⟨_,_,d,hd,_,hb⟩ := h
  by_contra! hh
  exact hb (sum_eq_zero fun i hi => sum_eq_zero fun j hj => hd.2 i j (hh i hi j (mem_compl.mp hj)))

theorem small_family (hn : 2 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 6)
    (hx : Feasible G x) (hc : Capped x) {L : Finset (Finset V)} (h : Family x r L) :
    L.card ≤ 1 := by
  have eq (A) (ha : A ∈ L) : A.card = 3 := by
    obtain ⟨hl,hr⟩ := (h.1 A ha).sides hn hx hc
    rw [card_compl] at hr
    omega
  refine card_le_one.mpr fun A ha B hb => ?_
  have hi : (A ∩ B).Nonempty := by
    by_contra hn
    have he := card_union_add_card_inter A B
    have hr := card_lt_univ_of_notMem (s := A ∪ B) (x := r)
      (by simp [(h.1 _ ha).1,(h.1 _ hb).1])
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,eq A ha,eq B hb] at he
    omega
  by_contra hne
  exact h.2 A ha B hb ⟨hi,fun hs => hne (eq_of_subset_of_card_le hs (by rw [eq _ ha,eq _ hb])),
    fun hs => hne (eq_of_subset_of_card_le hs (by rw [eq _ ha,eq _ hb])).symm⟩

end Gap.Tight
