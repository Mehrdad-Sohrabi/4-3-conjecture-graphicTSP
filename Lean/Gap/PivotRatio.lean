import Gap.PivotSavings

/-! # The ratio with the surviving costs paid by the LP slack -/
namespace Gap
open Finset Contraction Ear Ear.Wiring
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

def Cover.balance (C : Cover G) (P : Plan C.packing G) :=
  C.defect + min (∑ k, C.cycleTax P k) (∑ k, C.pivotTax P k)

theorem Cover.balance_tour (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (P : Plan C.packing G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.balance P := by
  obtain ⟨X,T,h⟩ := C.reach hg hn P
  unfold balance
  rcases le_total (∑ k, C.cycleTax P k) (∑ k, C.pivotTax P k) with hh|hh
  · rw [min_eq_left hh]
    exact h.wide_tour hg
  rw [min_eq_right hh]
  exact h.pivot_tour hg

def Cover.PivotBound (C : Cover G) :=
  ∃ P : Plan C.packing G, (C.balance P : ℝ) ≤ 2 * (LP G - Fintype.card V) + 2

theorem Cover.PivotBound.tour {C : Cover G} (h : C.PivotBound) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card V) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * LP G := by
  obtain ⟨P,hp⟩ := h
  obtain ⟨t,ht,hc⟩ := C.balance_tour hg hn P
  exact ⟨_,ht,by linarith⟩

def PivotClass (G : SimpleGraph V) :=
  Subcubic G ∨ TwoConnected G ∧ ∃ C : Cover G, C.PivotBound

theorem pivot_ratio : integralityRatio PivotClass = 4/3 := by
  apply integralityRatio_eq
  · intro W _ _ H y hn hy hh
    rcases hh with hs|⟨hg,C,hb⟩
    · obtain ⟨t,ht,hc⟩ := subcubic_tour (by omega) hy hs
      exact ⟨t,ht,by linarith⟩
    obtain ⟨t,ht,hc⟩ := hb.tour hg (by omega)
    exact ⟨_,ht,by linarith [hy.LP_le]⟩
  intro r hr
  exact Theta.subcubic_lower_bound fun H y hn hy hs => hr H y hn hy (.inl hs)

def Cover.Possible (C : Cover G) (k : C.Piece) :=
  ¬Noncut (Contraction.graph C.packing G) k ∨
    C.RingMember k ∧ ¬C.circlePart k ∧ C.allowance k ≤ 1

lemma Cover.no_charge {C : Cover G} (P : Plan C.packing G) {k : C.Piece}
    (h : ¬C.Possible k) : C.cycleTax P k = 0 := by
  have hn : Noncut (Contraction.graph C.packing G) k := by_contra fun hh => h (.inl hh)
  by_cases hc : C.circlePart k
  · exact (show C.cycleTax P k = _ from ite_eq_left hc).trans (ite_eq_left (.inl hn))
  rw [cycleTax,ite_eq_right hc,pivot_noncut hn,ringCharge]
  split
  · rename_i hr
    have hx : ¬ C.allowance k ≤ 1 := fun hh => h (.inr ⟨hr,hc,hh⟩)
    split <;> omega
  rfl

lemma Cover.low_charge (C : Cover G) (P : Plan C.packing G) (k : C.Piece) :
    C.cycleTax P k ≤ 2 := by
  by_cases hr : C.RingMember k
  · have ht : C.cutTax P k = 0 := ite_eq_right (fun hh => hh.1 hr)
    unfold cycleTax pivotTax hostTax trunkTax ringCharge
    rw [ht]
    split_ifs <;> omega
  have hs : ringCharge (C:=C) P.tree.root k = 0 := ite_eq_right hr
  by_cases ho : C.Ordinary k
  · have hu : 4 ≤ (fiber k).card := C.ordinary_size ho
    have ht : C.cutTax P k = 0 := ite_eq_right (fun hh => by have := hh.2.2.1;omega)
    unfold cycleTax pivotTax hostTax trunkTax
    rw [ht,hs]
    split_ifs <;> omega
  unfold cycleTax pivotTax hostTax trunkTax cutTax
  rw [hs,ite_eq_right ho]
  split_ifs <;> omega

theorem Cover.one_possible (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (hd : (C.defect : ℝ) ≤ 2 * (LP G - Fintype.card V))
    (h : ∀ i j, C.Possible i → C.Possible j → i = j) : C.PivotBound := by
  obtain ⟨v⟩ := (hg.connected hn).nonempty
  obtain ⟨P,_⟩ := Contraction.grow C.packing_host (hg.connected hn) (C.owner v)
  have hs : ∑ k, C.cycleTax P k ≤ 2 := by
    by_cases he : ∃ k, C.Possible k
    · obtain ⟨i,hi⟩ := he
      rw [sum_eq_single i]
      · exact C.low_charge P i
      · exact fun j _ hn => no_charge P (fun hj => hn (h j i hj hi))
      · simp
    push Not at he
    simp [no_charge P (he _)]
  have hl : min (∑ k, C.cycleTax P k) (∑ k, C.pivotTax P k) ≤ (2:ℕ) :=
    (min_le_left _ _).trans hs
  refine ⟨P,?_⟩
  unfold balance
  rw [Nat.cast_add]
  exact add_le_add hd (by exact_mod_cast hl)

end
end Gap
