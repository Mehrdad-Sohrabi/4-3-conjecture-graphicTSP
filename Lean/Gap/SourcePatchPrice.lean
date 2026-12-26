import Gap.SourcePatch

/-! Costs of the order outside a two-edge shore. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

namespace Patch

def strip (A B : E → V) (Z : Finset V) (M : E → ℕ) (e : E) :=
  if A e ∈ Z ∧ B e ∈ Z then 0 else M e

def fees (A B : E → V) (Z : Finset V) (R : E → Bool) (e : E) :=
  if A e ∈ Z ∧ B e ∈ Z then 0 else price R e

variable (h : Patch G L p a c d Z A B f)
include h

omit [Fintype X] in
theorem fee (j : E) (i : V) (hi : i ∉ Z) :
    (∑ e ∈ exits A i, fees A B Z (reserve A Z c a j) e) =
    (4:ℝ) - (if i = p then 4 else 0) - (if c ∈ Z ∧ i = a then 2 else 0) := by
  by_cases hip : i = p
  · subst i
    simp [h.sink,h.ne.symm]
  have h₁ := h.at_most_two _ hip
  obtain ⟨x,hx⟩ := h.down _ hip
  have h₂ := card_pos.mpr (show (exits A i).Nonempty from
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  have he : c ∈ Z ∧ i = a → (exits A i).card = 1 := by
    rintro ⟨hc,rfl⟩
    exact (h.second hc).unique h.toPlan
  let unit : ℝ := if (exits A i).card = 1 ∧ ¬ (c ∈ Z ∧ i = a) then 4 else 2
  have hc (e) (he : e ∈ exits A i) :
      fees A B Z (reserve A Z c a j) e = unit := by
    simp only [fees,price,reserve,(mem_filter.mp he).2,hi,false_and,ite_false,unit,
      decide_eq_true_eq]
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul]
  unfold unit
  by_cases hz : c ∈ Z ∧ i = a
  · rw [he hz,ite_eq_left hz,ite_eq_right hip]; norm_num [hz.1,hz.2]
  have hd : (exits A i).card = 1 ∨ (exits A i).card = 2 := by omega
  rcases hd with hd|hd <;> norm_num [hd,hip,hz]

omit [Fintype X] in
theorem outside_fee (j : E) :
    (∑ e ∈ univ.filter (fun e => A e ∉ Z), fees A B Z (reserve A Z c a j) e) =
      4 * ((Fintype.card V : ℝ) - Z.card) - 4 - (if c ∈ Z then 2 else 0) := by
  let U := univ.filter fun e => A e ∉ Z
  have hm (e) (he : e ∈ U) : A e ∈ Zᶜ := mem_compl.mpr (mem_filter.mp he).2
  rw [← sum_fiberwise_of_maps_to hm]
  have hx (i) (hi : i ∈ Zᶜ) : U.filter (fun e => A e = i) = exits A i := by
    ext e; simp [U,exits]; exact fun he => he.symm ▸ mem_compl.mp hi
  rw [sum_congr (s₂:=Zᶜ) (g:=fun i => (4:ℝ) - (if i = p then 4 else 0) -
       (if c ∈ Z ∧ i = a then 2 else 0)) rfl
      (fun i hi => by rw [hx i hi];exact h.fee j i (mem_compl.mp hi))]
  by_cases hc : c ∈ Z <;>
    simp [hc,sum_sub_distrib,h.outside,h.other,card_compl,Nat.cast_sub (card_le_univ Z)] <;> ring

def crossing (A B : E → V) (Z : Finset V) := univ.filter (fun e => A e ∈ Z ↔ B e ∉ Z)

variable [DecidableEq E] {j k : E}

omit [Fintype X] [Fintype V] in
theorem no_second (hj : A j ∈ Z) (_hj' : B j ∉ Z) (hcut : crossing A B Z = {j,k})
    (hc : c ∉ Z) : A k ∉ Z := by
  obtain ⟨i,hi,hm⟩ := exists_max_image Z f ⟨_,hj⟩
  obtain ⟨e,he⟩ := h.up i (ne_of_mem_of_not_mem hi hc) (ne_of_mem_of_not_mem hi h.outside)
  have hne : A e ∉ Z := by
    intro h'
    have := h.desc e
    rw [he] at this
    exact this.not_ge (hm _ h')
  have hmem : e ∈ crossing A B Z := by simp [crossing,hne,he,hi]
  rw [hcut,mem_insert,mem_singleton] at hmem
  exact (hmem.resolve_left (fun h => hne (h.symm ▸ hj))) ▸ hne

omit [Fintype X] in
theorem budget (hj : A j ∈ Z) (hj' : B j ∉ Z) (hne : j ≠ k)
    (hcut : crossing A B Z = {j,k}) :
    (∑ e, fees A B Z (reserve A Z c a j) e) ≤ 4 * ((Fintype.card V : ℝ) - Z.card) := by
  let F := fees A B Z (reserve A Z c a j)
  have hinside : (∑ e ∈ univ.filter (fun e => A e ∈ Z), F e) ≤
      (4:ℝ) + (if c ∈ Z then 2 else 0) := by
    let K := fun e => if A e ∈ Z then F e else 0
    have hk : (∑ e, K e) = ∑ e ∈ ({j,k} : Finset E), K e := by
      symm
      apply sum_subset (subset_univ _)
      intro e _ he
      have : e ∉ crossing A B Z := by rwa [hcut]
      have hb : A e ∈ Z → B e ∈ Z := fun ha => by
        by_contra hs; exact this (by simp [crossing,ha,hs])
      by_cases ha : A e ∈ Z
      · simp [K,F,fees,ha,hb ha]
      simp [K,ha]
    rw [sum_filter,hk,sum_pair hne]
    have hj₁ : K j = 4 := by simp [K,F,fees,price,reserve,hj,hj']
    rw [hj₁]
    apply add_le_add le_rfl
    by_cases hc : c ∈ Z
    · simp only [K,F,fees,price,reserve,ite_eq_left hc]
      split_ifs <;> simp_all
    simp [K,h.no_second hj hj' hcut hc,hc]
  rw [← sum_filter_add_sum_filter_not _ (fun e => A e ∈ Z),h.outside_fee]
  unfold F at hinside
  linarith

end Patch
end Gap.Source

