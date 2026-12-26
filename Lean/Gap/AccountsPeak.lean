import Gap.AccountsMixed
import Gap.AccountsOrdinary

/-! # What still costs more than the allowance in the ear construction? -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}

variable {r : C.Piece}

def peakSet := univ.filter (fun k : C.Piece => Contraction.Plain k ∧
  C.allowance k = 0 ∧ X.Peak k)

lemma peaks_apart {i j : C.Piece} (hi : i ∈ X.peakSet) (hj : j ∈ X.peakSet) :
    ¬(Contraction.graph C.packing G).Adj i j := by
  intro hh
  exact ((mem_filter.mp hi).2.2.2 j (host_adj hh.symm)).not_ge
    ((mem_filter.mp hj).2.2.2 i (host_adj hh)).le

lemma PricedSystem.nonring (h : X.PricedSystem r) (k : C.Piece) (hn : ¬C.RingMember k) :
    X.bill k ≤ C.allowance k + if k ∈ X.peakSet then 1 else 0 := by
  by_cases ho : C.Ordinary k
  · simp [bill,extra,ho]
  by_cases hp : Contraction.Plain k
  · rw [bill,ite_eq_left (Or.inr (.inl hp)),extra,ite_eq_right ho,ite_eq_left hp]
    by_cases he : k = r
    · subst k
      rw [h.root,card_empty]
      split_ifs <;> omega
    have hm : k ∈ ({r} : Finset C.Piece)ᶜ := by simp [he]
    have hu := (h.classified.2 k hm ho).2.2
    rcases h.protectedPlain k hm hp with hh|hh|hh
    · split_ifs <;> omega
    · rw [ite_eq_left hh];omega
    by_cases ha : C.allowance k = 0
    · have hx : k ∈ X.peakSet := mem_filter.mpr ⟨mem_univ _,hp,ha,hh⟩
      rw [ite_eq_left hx]
      split <;> omega
    split_ifs <;> omega
  have hcl := C.cycle_piece hp hn
  have hh := C.paid_allowance (A:=k) (fun hd => ho ⟨hcl,hd,C.ordinary _ hcl hd⟩)
  simp only [bill,ite_eq_right (show ¬(C.RingMember k ∨ Contraction.Plain k ∨ C.Ordinary k) by tauto)]
  omega

lemma PricedSystem.ring (h : X.PricedSystem r) (k : C.Piece) (hr : C.RingMember k) :
    X.bill k ≤ if k = r then 1 else 2 := by
  simp only [bill,hr,true_or,ite_true,extra]
  by_cases he : k = r
  · subst k
    rw [h.root,card_empty]
    split_ifs <;> omega
  by_cases ho : C.Ordinary k
  · rw [ite_eq_left ho]
    omega
  have hu := (h.classified.2 k (by simp [he]) ho).2.2
  split_ifs <;> omega

def ringCharge (r k : C.Piece) :=
  if C.RingMember k then (if k = r then 1 else 2) - C.allowance k else 0

theorem PricedSystem.bound (h : X.PricedSystem r) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      2 * ((C.defect + X.peakSet.card + ∑ k, ringCharge (C:=C) r k : ℕ) : ℝ) := by
  obtain ⟨t,ht,hc⟩ := h.tour X r
  refine ⟨t,ht,hc.trans ?_⟩
  have hs : ∑ k, X.bill k ≤ C.defect + X.peakSet.card + ∑ k, ringCharge (C:=C) r k := by
    have ha : ∑ k : C.Piece, C.allowance k = C.defect := by
      convert C.total_allowance using 2
      ext x; simp
    rw [← ha,← univ_inter X.peakSet,← filter_mem_eq_inter,card_filter,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    by_cases hh : C.RingMember k
    · have := h.ring X k hh
      rw [ringCharge,ite_eq_left hh]
      omega
    have := h.nonring X k hh
    omega
  gcongr

end Gap.Ear.Wiring
