import Poly.UnlockValidate

/-! # Checking the weak two-terminal price -/
namespace Poly.Unlock.Basic
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost

def weakTest (r : Route) (z : Trim.Pair) :=
  let n := r.1.length
  (check r.1 z.1 && evenB n z.1 && connected n z.1) &&
  (check r.1 z.2 && oddB r z.2 && connected n z.2) &&
    decide (total n z.1 + 2 * total n z.2 + 8 ≤ 8 * n)

variable {n : ℕ} {A B : Rows} {G : SimpleGraph (Fin n)} {p q : Fin n} {z : Trim.Pair}

theorem weakTest_iff (ha : Codes A G) :
    weakTest (A,p.val,q.val) z = true ↔ Good G p q z 4 := by
  have ho : oddB (A,p.val,q.val) z.2 = true ↔
      ∀ i, Odd (Gap.deg (tourMatrix n z.2) i) ↔ i = p ∨ i = q := by
    simp only [oddB,ha.1,alln,beq_iff_eq,mass_eq,Nat.odd_iff]
    apply forall_congr'; intro i
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,Fin.val_inj,Fin.val_inj]
  have ht : total n z.1 + 2 * total n z.2 + 8 ≤ 8*n ↔
      Gap.length (tourMatrix n z.1) + 2*Gap.length (tourMatrix n z.2) + (↑(4:ℕ):ℝ) ≤ 4*n := by
    have h₁ := total_eq n z.1
    have h₂ := total_eq n z.2
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  simp only [weakTest,ha.1,Bool.and_eq_true,check_iff ha,even_iff,ho,connected_iff,decide_eq_true_eq,ht]
  constructor
  · rintro ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,⟨⟨⟨h₅,h₆⟩,h₇⟩,h₈⟩⟩,h₉⟩
    exact ⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩,h₉⟩
  rintro ⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩,h₉⟩
  exact ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,⟨⟨⟨h₅,h₆⟩,h₇⟩,h₈⟩⟩,h₉⟩

theorem weakTest_time : ComputableInPolyTime (fun p : Route × Trim.Pair => weakTest p.1 p.2)
    (encPair ERoute Trim.EP) encBool := by
  unfold weakTest ERoute ER EL Trim.EP encE
  dsimp only
  polytime

def weakSelect (z : Route × List Trim.Pair) : Trim.Pair :=
  (z.2.filter (weakTest z.1)).headD ([],[])

theorem weakSelect_time : ComputableInPolyTime weakSelect (encPair ERoute (encList Trim.EP)) Trim.EP := by
  have h := filterWithInput (test:=fun z : Route × List Trim.Pair => weakTest z.1)
    (snd ERoute (encList Trim.EP)) (weakTest_time.comp ((fst (encPair ERoute (encList Trim.EP)) Trim.EP).fst'.prod
      (snd _ _)))
  exact listHeadDWithInput h (const ([],[]))

theorem weakSelect_spec {n : ℕ} {G : SimpleGraph (Fin n)} {A : Rows} {p q : Fin n}
    {l : List Trim.Pair} (ha : Codes A G) (h : ∃ z ∈ l, Good G p q z 4) :
    Good G p q (weakSelect ((A,p.val,q.val),l)) 4 := by
  obtain ⟨z,hz,ht⟩ := h
  have hz' := List.mem_filter.mpr ⟨hz,(weakTest_iff ha).mpr ht⟩
  have hmem : weakSelect ((A,p.val,q.val),l) ∈ l.filter (weakTest (A,p.val,q.val)) := by
    unfold weakSelect
    dsimp only
    cases he : l.filter (weakTest (A,p.val,q.val)) with
    | nil => exact (List.ne_nil_of_mem hz' he).elim
    | cons => exact List.mem_cons_self
  exact (weakTest_iff ha).mp (List.mem_filter.mp hmem).2

end Poly.Unlock.Basic
