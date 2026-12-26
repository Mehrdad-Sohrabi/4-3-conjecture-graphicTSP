import Gap.AccountsPrunedBill

/-! # No surcharge for any singleton member or any paid non-ring cycle -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

def trunkTax (C : Cover G) (P : Plan C.packing G) (k : C.Piece) :=
  if C.Ordinary k then
    if P.tree.Kept C.mandatory k ∧ k ≠ P.tree.root then 1 else 0
  else ringCharge (C:=C) P.tree.root k

namespace Installed

lemma ordinary_tax (h : C.Installed P X T) (ho : C.Ordinary k) :
    trunkBill X T k ≤ C.trunkTax P k := by
  rw [trunkBill,trunkTax,ite_eq_left ho,ite_eq_left ho]
  split
  · omega
  rename_i hx
  push Not at hx
  have hn : k ≠ P.tree.root := fun he => hx.2.2.ne_empty (he.symm ▸ h.root)
  suffices hh : P.tree.Kept C.mandatory k by simp [hh,hn]
  by_contra hh
  have hc := h.remote k hx.1 hh
  have hp := X.circle_open k (closed_circle X ho) (h.down k hx.1) hc.ge
  rw [hc] at hp
  exact hx.2.1 (by simpa using hp)

lemma limit (h : C.Installed P X T) (k : C.Piece) :
    trunkBill X T k ≤ C.allowance k + C.trunkTax P k := by
  by_cases ho : C.Ordinary k
  · exact (h.ordinary_tax ho).trans (Nat.le_add_left _ _)
  rw [trunkBill,trunkTax,ite_eq_right ho,ite_eq_right ho,Wiring.bill]
  by_cases hp : Contraction.Plain k
  · rw [ite_eq_left (Or.inr (.inl hp))]
    exact (h.plain_allowance h.useful k hp).trans (Nat.le_add_right _ _)
  by_cases hr : C.RingMember k
  · rw [ite_eq_left (.inl hr),ringCharge,ite_eq_left hr,extra,ite_eq_right ho,ite_eq_right hp]
    by_cases he : k = P.tree.root
    · subst k
      rw [h.root,card_empty]
      split_ifs <;> omega
    have hu := (h.open_counts he (fun he => ho (mem_filter.mp he).2)).2.2
    split_ifs <;> omega
  have hcl := C.cycle_piece hp hr
  have hh := C.paid_allowance (A:=k) (fun hd => ho ⟨hcl,hd,C.ordinary _ hcl hd⟩)
  rw [ite_eq_right (show ¬(C.RingMember k ∨ Contraction.Plain k ∨ C.Ordinary k) by tauto)]
  omega

theorem bound (h : C.Installed P X T) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + ∑ k, C.trunkTax P k : ℕ) := by
  obtain ⟨t,ht,hc⟩ := h.tour
  refine ⟨t,ht,hc.trans ?_⟩
  have ha : ∑ k : C.Piece, C.allowance k = C.defect := by
    convert C.total_allowance using 2
    ext x; simp
  rw [← ha,← sum_add_distrib]
  gcongr with i _
  exact h.limit i

end Installed
end Gap.Cover
