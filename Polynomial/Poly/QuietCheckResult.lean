import Poly.QuietCheckMachine

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Trim Poly.Unlock Poly.Unlock.Seam Poly.Block
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {Z : Finset (Fin n)} {x y : ↥Z} {s : Sheet}

theorem good_names {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {u v : V} {m : ℕ} (e : Fin m ≃ V) {z : Trim.Pair}
    (h : Unlock.Table e H u v z) : Good (H.comap e) (e.symm u) (e.symm v) z := by
  have hm (B : Rows) : tourMatrix m B = fun i j => Unlock.back e B (e i) (e j) := by
    funext i j
    simp [Unlock.back]
  have hd (B : Rows) (i : Fin m) : Gap.deg (tourMatrix m B) i = Gap.deg (Unlock.back e B) (e i) := by
    rw [hm]
    exact e.sum_comp _
  have hl (B : Rows) : Gap.length (tourMatrix m B) = Gap.length (Unlock.back e B) := by
    rw [hm,Gap.length,Gap.length,relabel_total]
  obtain ⟨hc,ho,hp⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [hm]
    exact fun _ _ => hc.symm _ _
  · rw [hm]
    exact fun i j => hc.supp _ _
  · intro i
    rw [hd]
    exact hc.even _
  · intro S hs hn
    rw [hm,relabel_cut]
    exact hc.conn _ hs.map (relabel_proper _ hn)
  · rw [hm]
    exact fun _ _ => ho.symm _ _
  · rw [hm]
    exact fun i j => ho.supp _ _
  · intro i
    rw [hd,ho.odd,← e.eq_symm_apply,← e.eq_symm_apply]
  · intro S hs hn
    rw [hm,relabel_cut]
    exact ho.conn _ hs.map (relabel_proper _ hn)
  rw [hl,hl]
  rw [← Fintype.card_congr e,Fintype.card_fin] at hp
  simpa using hp

theorem shore_back {L : List ℕ} (hl : Seam.Located (Equiv.refl (Fin n)) Z L) (B : Rows) :
    Unlock.back hl.chart (shoreMatrix L B) = fun i j => tourMatrix n B i.val j.val := by
  funext i j
  have hn (v : ↥Z) : L[(hl.chart.symm v).val] = v.val.val := by
    have he := hl.get (hl.chart.symm v)
    rw [Equiv.apply_symm_apply,List.getD_eq_getElem _ _ (hl.chart.symm v).isLt] at he
    exact he
  simp [Unlock.back,tourMatrix,matrixEntry,shoreMatrix,hn]

theorem shore_table {L : List ℕ} (hl : Seam.Located (Equiv.refl (Fin n)) Z L) :
    Unlock.Table hl.chart (Blocks.part C.packing Z) x y (shoreMatrix L s.2.1,shoreMatrix L s.2.2) ↔
    (∀ b, Replacement.Physical (Blocks.part C.packing Z) (s.state Z b)) ∧
    (∀ b v, Odd (Gap.deg (s.state Z b) v) ↔ b = true ∧ (v = x ∨ v = y)) ∧
    Gap.length (s.state Z false) + 2 * Gap.length (s.state Z true) ≤ 4 * (Z.card : ℝ) - 6 := by
  unfold Unlock.Table
  simp only [shore_back hl,Fintype.card_coe,le_sub_iff_add_le]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨?_,?_,h₃⟩
    · rintro (_|_)
      · exact ⟨h₁.symm,h₁.supp,h₁.conn⟩
      exact ⟨h₂.symm,h₂.supp,h₂.conn⟩
    rintro (_|_) v
    · rw [Bool.false_eq_true,false_and,iff_false]
      exact Nat.not_odd_iff_even.mpr (h₁.even v)
    exact (h₂.odd v).trans (and_iff_right rfl).symm
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨⟨(h₁ false).symm,(h₁ false).supp,?_,(h₁ false).conn⟩,
    ⟨(h₁ true).symm,(h₁ true).supp,?_,(h₁ true).conn⟩,h₃⟩
  · intro v
    exact Nat.not_odd_iff_even.mp (fun h => Bool.false_ne_true ((h₂ false v).mp h).1)
  exact fun v => (h₂ true v).trans (and_iff_right rfl)

theorem checkedMatrix_iff (h : Recorded d C) (hv : ∀ v : Fin n, v.val ∈ s.1.1 ↔ v ∈ Z)
    (x y : ↥Z) :
    checkedMatrix d s x.val.val y.val.val = true ↔
    (∀ b (u v : Fin n), ¬ (u ∈ Z ∧ v ∈ Z) → s.mat n b u v = 0) ∧
    (∀ b, Replacement.Physical (Blocks.part C.packing Z) (s.state Z b)) ∧
    (∀ b v, Odd (Gap.deg (s.state Z b) v) ↔ b = true ∧ (v = x ∨ v = y)) ∧
    Gap.length (s.state Z false) + 2 * Gap.length (s.state Z true) ≤ 4 * (Z.card : ℝ) - 6 := by
  let L := shoreNames n s.1.1
  have hl := shoreLocated hv
  have hc : Codes (Seam.induced (packing d) L) ((Blocks.part C.packing Z).comap hl.chart) :=
    hl.codes (show Codes (packing d) (C.packing.comap (Equiv.refl (Fin n))) from packing_codes h)
  have hix (u : ↥Z) : L.idxOf u.val.val = (hl.chart.symm u).val := hl.index u
  unfold checkedMatrix
  simp only [order_eq h,Bool.and_eq_true,shoreOutside_iff hv]
  apply and_congr
  · constructor
    · rintro ⟨h₁,h₂⟩ b
      cases b
      · exact h₁
      exact h₂
    exact fun h => ⟨h false,h true⟩
  unfold L at hix
  rw [hix x,hix y,test_iff hc,← shore_table hl]
  exact ⟨table_names hl.chart,good_names hl.chart⟩

end Poly.Layout.Physical.Remote
