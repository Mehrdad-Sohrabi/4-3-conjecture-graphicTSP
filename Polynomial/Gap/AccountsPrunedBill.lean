import Gap.AccountsPruned

/-! # Simultaneous pricing of pruned trees and subsequently attached ears -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

def trunkBill (X : Wiring C.packing G) (T : Finset C.Piece) (k : C.Piece) :=
  if C.Ordinary k then
    if k ∈ T ∨ X.pay k (base k) ∨ X.outs k = ∅ then 0 else 1
  else X.bill k

namespace Installed

lemma open_counts (h : C.Installed P X T) (hne : k ≠ P.tree.root)
    (ht : k ∉ T.filter C.Ordinary) :
    X.Down k ∧ 1 ≤ (X.outs k).card ∧ (X.outs k).card ≤ 2 := by
  by_cases hm : k ∈ T
  · exact h.classified.2 _ hm (fun ho => ht (mem_filter.mpr ⟨hm,ho⟩))
  exact ⟨h.down k hm,h.counts k hm hne⟩

lemma root_price (h : C.Installed P X T) (v : V) (hv : v ∈ fiber P.tree.root) :
    GateCan G X.a X.b (fiber P.tree.root) {v} X.level
      (base P.tree.root + 2 * trunkBill X T P.tree.root - 4) := by
  apply GateCan.mono (X.root_price _ h.root _ hv)
  have hl : X.extra P.tree.root ≤ trunkBill X T P.tree.root := by
    unfold trunkBill Wiring.bill extra
    rw [h.root,card_empty]
    split_ifs <;> omega
  linarith [show (X.extra P.tree.root : ℝ) ≤ trunkBill X T P.tree.root by exact_mod_cast hl]

lemma open_price (h : C.Installed P X T) (hne : k ≠ P.tree.root)
    (ht : k ∉ T.filter C.Ordinary) : X.pay k (base k + 2 * trunkBill X T k) := by
  obtain ⟨hd,hl,hu⟩ := h.open_counts hne ht
  unfold trunkBill
  by_cases ho : C.Ordinary k
  · rw [ite_eq_left ho]
    split
    · rename_i hh
      rw [Nat.cast_zero,mul_zero,add_zero]
      rcases hh with hh|hh|hh
      · exact (ht (mem_filter.mpr ⟨hh,ho⟩)).elim
      · exact hh
      simp [hh] at hl
    apply GateCan.mono (X.circle_open k (closed_circle X ho) hd hl)
    gcongr
    omega
  rw [ite_eq_right ho,Wiring.bill]
  split
  · exact X.open_price k ho hd hl hu
  rename_i hx
  push Not at hx
  rw [Nat.cast_one,mul_one]
  exact h.paid_cycle hne hx.2.1 hx.1 ho

theorem tour (h : C.Installed P X T) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, trunkBill X T k : ℕ) := by
  obtain ⟨v,hv⟩ := Contraction.onto C.packing P.tree.root
  refine X.combine P.tree.root h.classified.1
    (fun hm => h.root_not (mem_filter.mp hm).1) v (trunkBill X T) ?_
  intro k hk
  by_cases he : k = P.tree.root
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact h.root_price v (mem_fiber.mpr hv)
  rw [ite_eq_right he,ite_eq_right he,sub_zero]
  exact h.open_price he hk

end Installed
end Gap.Cover
