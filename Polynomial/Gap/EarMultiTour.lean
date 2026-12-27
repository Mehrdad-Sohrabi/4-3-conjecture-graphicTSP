import Gap.EarMultiPrice

/-! # Pruned-tree bound on the original two-connected graph -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

namespace Reached

lemma root_price (h : C.Reached P X T) (v : V) (hv : v ∈ fiber P.tree.root) :
    GateCan G X.a X.b (fiber P.tree.root) {v} X.level
      (base P.tree.root + 2 * (C.allowance P.tree.root + C.hostTax P P.tree.root : ℕ) - 4) := by
  apply GateCan.mono (X.root_price _ h.root _ hv)
  have hl : X.extra P.tree.root ≤ C.allowance P.tree.root + C.hostTax P P.tree.root := by
    unfold extra
    rw [h.root,card_empty]
    by_cases ho : C.Ordinary P.tree.root
    · rw [ite_eq_left ho];omega
    by_cases hp : Contraction.Plain P.tree.root
    · rw [ite_eq_right ho,ite_eq_left hp]
      split <;> omega
    by_cases hr : C.RingMember P.tree.root
    · rw [hostTax,trunkTax,ite_eq_right ho,ringCharge,ite_eq_left hr,ite_eq_left rfl]
      split_ifs <;> omega
    have hcl := C.cycle_piece hp hr
    have hh := C.paid_allowance (A:=P.tree.root) (fun hd => ho ⟨hcl,hd,C.ordinary _ hcl hd⟩)
    split_ifs <;> omega
  rw [add_sub_right_comm]
  gcongr

lemma open_price (h : C.Reached P X T) (hg : TwoConnected G) (hne : k ≠ P.tree.root)
    (ht : k ∉ T.filter C.Ordinary) :
    X.pay k (base k + 2 * (C.allowance k + C.hostTax P k : ℕ)) := by
  obtain ⟨hd,hl,hu⟩ := h.open_counts hne ht
  by_cases ho : C.Ordinary k
  · apply GateCan.mono (X.circle_open k (Installed.closed_circle X ho) hd hl)
    gcongr
    by_cases hc : (X.outs k).card = 2
    · have hm := h.pair_kept (fun hm => ht (mem_filter.mpr ⟨hm,ho⟩)) hc
      rw [hostTax,trunkTax,ite_eq_left ho,ite_eq_left ⟨hm,hne⟩]
      omega
    omega
  by_cases hp : Contraction.Plain k
  · apply GateCan.mono (X.open_price _ ho hd hl hu)
    gcongr
    exact (h.plain_noncut_allowance hg h.useful k hp).trans (Nat.le_add_right _ _)
  by_cases hr : C.RingMember k
  · apply GateCan.mono (X.open_price _ ho hd hl hu)
    gcongr
    rw [hostTax,trunkTax,ite_eq_right ho,ringCharge,ite_eq_left hr,ite_eq_right hne,
      extra,ite_eq_right ho,ite_eq_right hp]
    split <;> omega
  exact h.paid_cycle hne hp hr ho

theorem tour (h : C.Reached P X T) (hg : TwoConnected G) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + ∑ k, C.hostTax P k : ℕ) := by
  have ha : ∑ k : C.Piece, C.allowance k = C.defect := by
    convert C.total_allowance using 2
    ext x; simp
  rw [← ha,← sum_add_distrib]
  obtain ⟨v,hv⟩ := Contraction.onto C.packing P.tree.root
  refine X.combine P.tree.root h.classified.1
    (fun hm => h.kept _ (.inl rfl) (mem_filter.mp hm).1) v
    (fun k => C.allowance k + C.hostTax P k) ?_
  intro k hk
  by_cases he : k = P.tree.root
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact h.root_price v (mem_fiber.mpr hv)
  rw [ite_eq_right he,ite_eq_right he,sub_zero]
  exact h.open_price hg he hk

end Reached

theorem host_tour (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (P : Plan C.packing G) : ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + ∑ k, C.hostTax P k : ℕ) := by
  obtain ⟨X,T,h⟩ := C.reach hg hn P
  exact h.tour hg

theorem host_lp (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (P : Plan C.packing G) {x : V → V → ℝ}
    (hd : (C.defect : ℝ) ≤ 2 * (cost x - Fintype.card V))
    (hp : ∑ k, C.hostTax P k ≤ 2) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  obtain ⟨t,ht,hc⟩ := C.host_tour hg hn P
  have hl : ((∑ k, C.hostTax P k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hp
  rw [Nat.cast_add] at hc
  exact ⟨_,ht,by linarith⟩

end Gap.Cover
