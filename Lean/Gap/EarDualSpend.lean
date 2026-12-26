import Gap.SourcePatchPrice
import Gap.SourceDualLaw

/-! # Cost of a source shore with two outer sinks -/
noncomputable section
namespace Gap.Source.Dual
open Finset Sum Labelled Terminal Circle.Stem Slots
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {Z : Finset V} {j k : E}

theorem spend (h : Dual G c p a A B f) (_hc : c ∈ Z) (hp : p ∉ Z) (ha : a ∉ Z)
    (hj : A j ∈ Z) (hj' : B j ∉ Z) (hne : j ≠ k) (hcut : Patch.crossing A B Z = {j,k}) :
    (∑ e, Patch.fees A B Z (fun e => if A e ∈ Z then decide (e = j) else sole A e) e)
      ≤ 4 * ((Fintype.card V : ℝ) - Z.card) - 2 := by
  let F := Patch.fees A B Z (fun e => if A e ∈ Z then decide (e = j) else sole A e)
  have hin : (∑ e ∈ univ.filter (fun e => A e ∈ Z), F e) ≤ 6 := by
    let K := fun e => if A e ∈ Z then F e else 0
    have hk : (∑ e, K e) = ∑ e ∈ ({j,k} : Finset E), K e := by
      symm
      apply sum_subset (subset_univ _)
      intro e _ he
      have : e ∉ Patch.crossing A B Z := by rwa [hcut]
      have hb : A e ∈ Z → B e ∈ Z := fun ha => by
        by_contra hs; exact this (by simp [Patch.crossing,ha,hs])
      by_cases ha : A e ∈ Z
      · simp [K,F,Patch.fees,ha,hb ha]
      simp [K,ha]
    rw [sum_filter,hk,sum_pair hne]
    have hj₁ : K j = 4 := by simp [K,F,Patch.fees,price,hj,hj']
    rw [hj₁]
    by_cases h₁ : A k ∈ Z <;> by_cases h₂ : B k ∈ Z <;>
      norm_num [K,F,Patch.fees,price,h₁,h₂,hne.symm]
  have hout : (∑ e ∈ univ.filter (fun e => A e ∉ Z), F e) ≤
      4 * ((Fintype.card V : ℝ) - Z.card) - 8 := by
    let U := univ.filter fun e => A e ∉ Z
    have hm (e) (he : e ∈ U) : A e ∈ Zᶜ := mem_compl.mpr (mem_filter.mp he).2
    rw [← sum_fiberwise_of_maps_to hm]
    have hx (i) (hi : i ∈ Zᶜ) : U.filter (fun e => A e = i) = exits A i := by
      ext e; simp [U,exits]; exact fun he => he.symm ▸ mem_compl.mp hi
    let q (v : V) := (4 : ℝ) - (if v = p then 4 else 0) - if v = a then 4 else 0
    have hq : (∑ v ∈ Zᶜ, q v) = 4 * ((Fintype.card V : ℝ) - Z.card) - 8 := by
      simp [q,sum_sub_distrib,hp,ha,card_compl,Nat.cast_sub (card_le_univ Z)]
      ring
    rw [← hq]
    apply sum_le_sum
    intro v hv
    rw [hx v hv]
    by_cases hi : Inner p a v
    · obtain ⟨e,he⟩ := h.down v hi
      have hpos := card_pos.mpr (show (exits A v).Nonempty from
        ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
      have := h.bound v hi
      have hprice : ∀ d ∈ exits A v, F d = if (exits A v).card = 1 then (4 : ℝ) else 2 := by
        intro d hd
        simp [F,Patch.fees,sole,price,(mem_filter.mp hd).2,mem_compl.mp hv]
      rw [sum_congr rfl hprice]
      have ht : (exits A v).card = 1 ∨ (exits A v).card = 2 := by omega
      rcases ht with h'|h' <;> norm_num [q,hi.1,hi.2,h']
    have hn : exits A v = ∅ := eq_empty_of_forall_notMem fun e he =>
      hi ((mem_filter.mp he).2 ▸ h.tails e)
    have := h.region.distinct
    rw [hn,sum_empty]
    unfold q
    split_ifs <;> grind
  change (∑ e, F e) ≤ _
  rw [← sum_filter_add_sum_filter_not _ (fun e => A e ∈ Z)]
  linarith

end Gap.Source.Dual
