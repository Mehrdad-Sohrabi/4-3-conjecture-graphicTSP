import Gap.TightBasis

/-! # Bounding the surcharge by the number of extra tight rows -/
noncomputable section
namespace Gap.Tight
open Finset Slots Incidence Bipolar
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {x : V → V → ℝ} {B : Finset (Finset V)}

theorem count (hx : Feasible G x) (hc : Capped x) (he : Essential G x) (i : V) :
    (neigh G i).card = (fracRow x i).card + (units x i).card ∧
    deg x i = ∑ j ∈ fracRow x i, x i j + (units x i).card := by
  have hdis : Disjoint (fracRow x i) (units x i) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (mem_fracRow.mp hj).2.ne ((mem_filter.mp hj').2)
  have ha : neigh G i = fracRow x i ∪ units x i := by
    ext j
    simp only [mem_neigh,mem_union,mem_fracRow,units,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      rcases (hc i j).eq_or_lt with h'|h'
      · exact .inr h'
      exact .inl ⟨he.positive _ _ h,h'⟩
    · intro h
      by_contra hz
      have := hx.supp i j hz
      simp [Frac,this] at h
  have hu : ∑ j ∈ units x i, x i j = ((units x i).card : ℝ) := by
    rw [sum_congr (s₂ := units x i) (g := fun _ => (1 : ℝ)) rfl
      (fun j hj => (mem_filter.mp hj).2)]
    simp
  refine ⟨by rw [ha,card_union_of_disjoint hdis],?_⟩
  rw [← hu,← sum_union hdis,← ha]
  exact (sum_subset (subset_univ _) fun j _ hj => hx.supp i j (mt mem_neigh.mpr hj)).symm

theorem local_extra (hn : 2 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x)
    (he : Essential G x) (i : V) :
    (extra G i : ℝ) + (if i ∈ active x then 2 else 0) ≤
      (fracRow x i).card + (deg x i - 2) := by
  obtain ⟨hd,hw⟩ := count hx hc he i
  unfold extra
  rw [hd]
  by_cases hi : i ∈ active x
  · obtain ⟨h₂,hf⟩ := (mem_filter.mp hi).2
    have hm : 0 < ∑ j ∈ fracRow x i, x i j := sum_pos
      (fun j hj => (mem_fracRow.mp hj).1) hf
    have hu : (units x i).card < 2 := by
      exact_mod_cast (show ((units x i).card : ℝ) < 2 by linarith)
    have hfr := (block_size (s:=fracRow x i) (z:=x) (i:=i) Subset.rfl hf
      ⟨2 - ((units x i).card : ℤ),by push_cast;linarith⟩).1
    rw [ite_eq_left hi,h₂,sub_self,add_zero]
    norm_cast
    omega
  rw [ite_eq_right hi,add_zero]
  have h₂ := hx.two_le_deg hn i
  by_cases hh : 3 ≤ (fracRow x i).card + (units x i).card
  · rw [Nat.cast_sub hh,Nat.cast_add,Nat.cast_ofNat]
    have hm : 0 ≤ ∑ j ∈ fracRow x i, x i j := sum_nonneg fun j _ => hx.nonneg _ _
    linarith
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
  exact add_nonneg (Nat.cast_nonneg _) (by linarith)

theorem surplus_le (hn : 2 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x)
    (he : Essential G x) (h : Determines x B) :
    (surplus G : ℝ) ≤ 2 * B.card + 2 * (cost x - Fintype.card V) := by
  have hl := sum_le_sum (s := univ) fun i _ => local_extra hn hx hc he i
  have hr : (∑ i, ((fracRow x i).card : ℝ)) ≤ 2 * ((active x).card + (B.card : ℝ)) := by
    exact_mod_cast rank hx h
  simp only [sum_add_distrib,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,nsmul_eq_mul] at hl
  simp only [surplus,Nat.cast_sum,cost]
  linarith

theorem tour (hn : 4 ≤ Fintype.card V) (hg : TwoConnected G)
    (hx : Feasible G x) (hc : Capped x) (he : Essential G x) (h : Determines x B) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      2 * (cost x + Fintype.card V - 1 + B.card) := by
  obtain ⟨t,ht,hb⟩ := bound hn hg
  exact ⟨t,ht,by linarith [surplus_le (by omega) hx hc he h]⟩

theorem paid (hn : 4 ≤ Fintype.card V) (hg : TwoConnected G)
    (hx : Feasible G x) (hc : Capped x) (he : Essential G x) (h : Determines x B)
    (hb : (B.card : ℝ) ≤ cost x - Fintype.card V + 1) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  obtain ⟨t,ht,hl⟩ := tour hn hg hx hc he h
  exact ⟨t,ht,by linarith⟩

end Gap.Tight
