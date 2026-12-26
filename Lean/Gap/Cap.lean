import Gap.Common

/-!
# Capping the graphic subtour relaxation (Lemma 1.1)

A finite descent argument works directly on *every* feasible point. Tentatively
erase a heavy edge. Among shores separating its ends, oriented from the first
to the second, at most one has remaining mass less than one. Restore exactly
one copy of the edge, then fill that single shortfall on a different edge.
This never increases total cost, nor does it spoil any established upper bound.
-/
noncomputable section

namespace Gap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x : V → V → ℝ} {u v : V}

namespace Capping

private structure Weights (G : SimpleGraph V) (x : V → V → ℝ) : Prop where
  symm : ∀ i j, x i j = x j i
  nonneg : ∀ i j, 0 ≤ x i j
  supp : ∀ i j, ¬ G.Adj i j → x i j = 0

/-- Add `d` to both entries for the unordered pair `u v`. -/
private def shift (x : V → V → ℝ) (u v : V) (d : ℝ) (i j : V) :=
  x i j + (if j = v then if i = u then d else 0 else 0) +
    (if j = u then if i = v then d else 0 else 0)

omit [Fintype V] in
private theorem shift_eval (x : V → V → ℝ) (huv : u ≠ v) (d : ℝ) (i j : V) :
    shift x u v d i j =
      if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then x i j + d else x i j := by
  unfold shift
  split_ifs <;> grind

private theorem shift_cost (x : V → V → ℝ) (u v : V) (d : ℝ) :
    cost (shift x u v d) = cost x + d := by
  simp [shift, cost, deg, Finset.sum_add_distrib]
  ring

private theorem shift_cut (x : V → V → ℝ) (u v : V) (d : ℝ) (S : Finset V) :
    cut (shift x u v d) S =
      cut x S + if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then d else 0 := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [cut, shift, Finset.sum_add_distrib, hu, hv]

omit [Fintype V] in
private theorem shift_weights (hx : Weights G x) (huv : G.Adj u v) {d : ℝ}
    (hd : 0 ≤ x u v + d) : Weights G (shift x u v d) := by
  constructor
  · intro i j
    rw [shift_eval x huv.ne, shift_eval x huv.ne, hx.symm i j]
    split_ifs <;> first | rfl | grind
  · intro i j
    rw [shift_eval x huv.ne]
    split
    · rename_i hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd
      · rw [hx.symm]
        exact hd
    · exact hx.nonneg _ _
  · intro i j hij
    rw [shift_eval x huv.ne, ite_eq_right, hx.supp i j hij]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hij huv
    · exact hij huv.symm

omit [Fintype V] in
private theorem shift_cap (hx : Weights G x) (huv : G.Adj u v) {d : ℝ}
    (hd : x u v + d ≤ 1) (i j : V) (hij : x i j ≤ 1) :
    shift x u v d i j ≤ 1 := by
  rw [shift_eval x huv.ne]
  split
  · rename_i he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · rw [hx.symm]
      exact hd
  · exact hij

private theorem cut_flip (hx : Weights G x) (S : Finset V) :
    cut x Sᶜ = cut x S := by
  unfold cut
  rw [compl_compl, Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  exact fun j _ => hx.symm _ _

private theorem cut_entry_le (hx : Weights G x) {S : Finset V} (hu : u ∈ S)
    (hv : v ∉ S) : x u v ≤ cut x S := by
  exact (single_le_sum (fun j _ => hx.nonneg u j) (mem_compl.mpr hv)).trans
    (single_le_sum (f := fun i => ∑ j ∈ Sᶜ, x i j)
      (fun i _ => sum_nonneg fun j _ => hx.nonneg i j) hu)

private theorem cut_inter_le (hx : Weights G x) (S T : Finset V) :
    cut x (S ∩ T) ≤ cut x S + cut x T := by
  unfold cut
  rw [Finset.compl_inter]
  calc
    _ ≤ ∑ i ∈ S ∩ T, ((∑ j ∈ Sᶜ, x i j) + ∑ j ∈ Tᶜ, x i j) := by
      apply sum_le_sum
      intro i _
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => hx.nonneg i j)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add
        (sum_le_sum_of_subset_of_nonneg inter_subset_left
          (fun i _ _ => sum_nonneg fun j _ => hx.nonneg i j))
        (sum_le_sum_of_subset_of_nonneg inter_subset_right
          (fun i _ _ => sum_nonneg fun j _ => hx.nonneg i j))

private theorem unique_short {w : V → V → ℝ} (hw : Weights G w)
    (hvalid : ∀ U : Finset V, U.Nonempty → u ∉ U → v ∉ U → 2 ≤ cut w U)
    {S T : Finset V} (huS : u ∈ S) (hvS : v ∉ S) (hS : cut w S < 1)
    (huT : u ∈ T) (hvT : v ∉ T) (hT : cut w T < 1) :
    S = T := by
  have hsub : ∀ A B : Finset V, u ∈ B → v ∉ A → cut w A < 1 → cut w B < 1 → A ⊆ B := by
    intro A B hub hva ha hb i hi
    by_contra hib
    have h₁ := hvalid (A ∩ Bᶜ) ⟨i, mem_inter.mpr ⟨hi, mem_compl.mpr hib⟩⟩
      (by simp [hub]) (by simp [hva])
    have h₂ := cut_inter_le hw A Bᶜ
    rw [cut_flip hw] at h₂
    linarith
  exact Subset.antisymm (hsub S T huT hvS hS hT) (hsub T S huS hvT hT hS)

private theorem cap_one (hG : Bridgeless G) (hx : Feasible G x)
    (h : 1 < x u v) :
    ∃ y, Feasible G y ∧ cost y ≤ cost x ∧ y u v ≤ 1 ∧
      ∀ i j, x i j ≤ 1 → y i j ≤ 1 := by
  have hX : Weights G x := ⟨hx.symm, hx.nonneg, hx.supp⟩
  have huv : G.Adj u v := by
    by_contra hno
    rw [hx.supp _ _ hno] at h
    norm_num at h
  let w := shift x u v (-x u v)
  have hw : Weights G w := shift_weights hX huv (by simp)
  have hwuv : w u v = 0 := by simp [w, shift_eval x huv.ne]
  have hvalid : ∀ U : Finset V, U.Nonempty → u ∉ U → v ∉ U → 2 ≤ cut w U := by
    intro U hne hu hv
    simpa [w, shift_cut, hu, hv] using
      hx.cuts U hne (by intro H; apply hu; simp [H])
  let z := shift w u v 1
  have hz : Weights G z := shift_weights hw huv (by simp [hwuv])
  have hzuv : z u v ≤ 1 := by simp [z, shift_eval w huv.ne, hwuv]
  have hzc : ∀ i j, x i j ≤ 1 → z i j ≤ 1 :=
    fun i j hij => shift_cap hw huv (by simp [hwuv]) i j
      (shift_cap hX huv (by simp) i j hij)
  have hzCost : cost z = cost x - x u v + 1 := by
    simp only [z, w, shift_cost, sub_eq_add_neg]
  have finish : ∀ y, Weights G y → (∀ S, cut z S ≤ cut y S) →
      (∀ S : Finset V, u ∈ S → v ∉ S → 2 ≤ cut y S) → Feasible G y := by
    intro y hy hmon hsep
    refine ⟨hy.symm, hy.nonneg, hy.supp, ?_⟩
    intro S hne hproper
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · apply le_trans _ (hmon S)
        simpa [z, w, shift_cut, hu, hv] using hx.cuts S hne hproper
      · exact hsep S hu hv
    · by_cases hv : v ∈ S
      · rw [← cut_flip hy S]
        exact hsep Sᶜ (mem_compl.mpr hu) (by simp [hv])
      · apply le_trans _ (hmon S)
        simpa [z, w, shift_cut, hu, hv] using hx.cuts S hne hproper
  by_cases hall : ∀ S : Finset V, u ∈ S → v ∉ S → 1 ≤ cut w S
  · refine ⟨z, finish z hz (fun _ => le_rfl) ?_, by linarith, hzuv, hzc⟩
    intro S hu hv
    simp [z, shift_cut, hu, hv]
    linarith [hall S hu hv]
  push Not at hall
  obtain ⟨S, hu, hv, hS⟩ := hall
  obtain ⟨a, ha, b, hb, hab, hother⟩ := hG S u v hu hv huv
  have hza : z a b = w a b := by
    rw [show z = shift w u v 1 from rfl, shift_eval w huv.ne, ite_eq_right]
    grind
  let d := 1 - cut w S
  have hd : 0 ≤ d := sub_nonneg.mpr hS.le
  have hsum : z a b + d ≤ 1 := by
    rw [hza]
    unfold d
    linarith [cut_entry_le hw ha hb]
  let y := shift z a b d
  have hy : Weights G y := shift_weights hz hab (add_nonneg (hz.nonneg a b) hd)
  have hmon : ∀ T, cut z T ≤ cut y T := by
    intro T
    rw [show y = shift z a b d from rfl, shift_cut z a b d T]
    apply le_add_of_nonneg_right
    split <;> simp [hd]
  refine ⟨y, finish y hy hmon ?_, ?_, shift_cap hz hab hsum u v hzuv,
    fun i j hij => shift_cap hz hab hsum i j (hzc i j hij)⟩
  · intro T huT hvT
    by_cases ht : cut w T < 1
    · have hef := unique_short hw hvalid hu hv hS huT hvT ht
      subst T
      simp [y, z, shift_cut, hu, hv, ha, hb, d]
      linarith
    · apply le_trans _ (hmon T)
      simp [z, shift_cut, huT, hvT]
      linarith
  · have hs := hx.cuts S ⟨u, hu⟩ (by intro H; apply hv; simp [H])
    have hws : cut w S = cut x S - x u v := by
      simp [w, shift_cut, hu, hv, sub_eq_add_neg]
    rw [show y = shift z a b d from rfl, shift_cost, hzCost]
    unfold d
    linarith

end Capping

/-- Lemma 1.1, strengthened to cap any feasible input without increasing its cost. -/
theorem cap_feasible (hG : Bridgeless G) (hx : Feasible G x) :
    ∃ y, Feasible G y ∧ Capped y ∧ cost y ≤ cost x := by
  have haux : ∀ A : Finset (V × V), ∃ y, Feasible G y ∧ cost y ≤ cost x ∧
      ∀ e ∈ A, y e.1 e.2 ≤ 1 := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨x, hx, le_rfl, by simp⟩
    | @insert e A _ ih =>
      obtain ⟨y, hy, hc, hcap⟩ := ih
      by_cases h : y e.1 e.2 ≤ 1
      · exact ⟨y, hy, hc, by simpa using And.intro h hcap⟩
      · obtain ⟨z, hz, hcost, he, hold⟩ := Capping.cap_one hG hy (lt_of_not_ge h)
        refine ⟨z, hz, hcost.trans hc, ?_⟩
        intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact he
        · exact hold _ _ (hcap f hf)
  obtain ⟨y, hy, hc, hbound⟩ := haux univ
  exact ⟨y, hy, fun i j => hbound (i, j) (mem_univ _), hc⟩

end Gap
