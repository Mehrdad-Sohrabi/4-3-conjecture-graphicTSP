import Gap.AccountsGrouped
import Gap.AccountsResidual

/-! # A cover criterion independent of the selected links

All rings located in the same bridgeless member are treated together.
The number of rings within such a member is unrestricted. -/
namespace Gap.Cover
open Finset Contraction Contraction.Plan Accounts
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G)

def circlePart (k : C.Piece) :=
  (∀ v ∈ fiber k, (Slots.neigh (core C.packing) v).card = 2) ∧ 4 ≤ (fiber k).card

def demand (r k : C.Piece) : ℕ :=
  if Contraction.Plain k then C.allowance k
  else if C.circlePart k then (if k = r then 0 else 1)
  else if k = r then 1 else 2

def Budgeted : Prop := ∃ r : C.Piece, ∑ k, C.demand r k ≤ C.defect + 2

variable {C}
lemma Augmentation.charge_le (H : C.Augmentation) (k : C.Piece) :
    H.chargeCount k ≤ C.demand H.plan.tree.root k := by
  unfold chargeCount demand
  by_cases hk : Contraction.Plain k
  · rw [ite_eq_left hk,ite_eq_left hk]
    split
    · rename_i h
      exact C.leaf_allowance H.plan hk h.1
    omega
  rw [ite_eq_right hk,ite_eq_right hk]
  have eq : H.standard k ↔ C.circlePart k := by
    unfold standard circlePart
    exact and_congr (forall_congr' (fun v => forall_congr' (fun hv => by rw [H.inner_card k v hv]))) Iff.rfl
  have hx : (H.outs k).card ≤ 2 := (H.counts k).2
  by_cases hr : k = H.plan.tree.root
  · have he : H.outs k = ∅ := (H.counts k).1.mpr hr
    have ht : H.ThinSites k := by
      have hem (v) (hv : v ∈ fiber k) : H.port k v = ∅ :=
        subset_empty.mp (he ▸ H.port_sub k hv)
      refine ⟨by rw [hem _ (mem_fiber.mpr (H.plan.lo k))]; simp,?_⟩
      intro v hv _
      rw [hem v hv,card_empty,add_zero]
      exact H.small k v hv
    by_cases hs : H.standard k
    · rw [ite_eq_left hs,ite_eq_left (eq.mp hs),he,card_empty]
      simp
    rw [ite_eq_right hs,ite_eq_right (mt eq.mpr hs),ite_eq_left hr,feeCount,ite_eq_left ht]
    split <;> omega
  by_cases hs : H.standard k
  · rw [ite_eq_left hs,ite_eq_left (eq.mp hs),ite_eq_right hr]
    omega
  rw [ite_eq_right hs,ite_eq_right (mt eq.mpr hs),ite_eq_right hr,feeCount]
  split_ifs <;> omega

theorem via_demand (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G)
    (C : Cover G) (r : C.Piece) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, C.demand r k : ℕ) := by
  obtain ⟨H,hr⟩ := C.augment hg hn r
  obtain ⟨t,ht,hcost⟩ := H.pooled hg
  have hle : ((∑ k, H.chargeCount k : ℕ) : ℝ) ≤ (∑ k, C.demand r k : ℕ) := by
    rw [← hr]
    exact_mod_cast sum_le_sum (s:=univ) fun k _ => H.charge_le k
  exact ⟨_,ht,by linarith⟩

theorem Budgeted.tour (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G) (h : C.Budgeted) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨t,ht,hc⟩ := via_demand hn hg C r
  have hh : ((∑ k, C.demand r k : ℕ) : ℝ) ≤ C.defect + (2:ℝ) := by exact_mod_cast hr
  exact ⟨_,ht,by linarith⟩

end
end Gap.Cover
