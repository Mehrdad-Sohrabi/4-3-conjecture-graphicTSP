import Gap.AccountsPrunedCost

/-! # A cover criterion permitting arbitrary unpaid plain chains -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

def Prunable (C : Cover G) :=
  TwoConnected (Contraction.graph C.packing G) ∧ 3 ≤ Fintype.card C.Piece ∧
    ∃ P : Plan C.packing G, Nontrivial (C.TrunkV P) ∧ ∑ k, C.trunkTax P k ≤ 2

theorem Prunable.tour (h : C.Prunable) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect := by
  obtain ⟨hq,hs,P,inst,hp⟩ := h
  obtain ⟨X,T,h⟩ := C.install hg hn P hq hs
  obtain ⟨t,ht,hc⟩ := h.bound
  have hl : ((∑ k, C.trunkTax P k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hp
  rw [Nat.cast_add] at hc
  exact ⟨_,ht,by linarith⟩

theorem Installed.ringless (h : C.Installed P X T) (hr : C.Ringless)
    (he : ∀ k, C.Ordinary k → P.tree.Kept C.mandatory k → k = P.tree.root) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  have hz (k : C.Piece) : C.trunkTax P k = 0 := by
    unfold trunkTax ringCharge
    rw [ite_eq_right (C.no_ring hr k)]
    split
    · rename_i ho
      exact ite_eq_right (fun hh => hh.2 (he k ho hh.1))
    rfl
  simpa only [hz,sum_const_zero,add_zero] using h.bound

theorem pruned_ringless (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (P : Plan C.packing G) [Nontrivial (C.TrunkV P)]
    (hq : TwoConnected (Contraction.graph C.packing G))
    (hs : 3 ≤ Fintype.card C.Piece) (hr : C.Ringless)
    (he : ∀ k, C.Ordinary k → P.tree.Kept C.mandatory k → k = P.tree.root) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  obtain ⟨X,T,h⟩ := C.install hg hn P hq hs
  exact h.ringless hr he

end Gap.Cover
