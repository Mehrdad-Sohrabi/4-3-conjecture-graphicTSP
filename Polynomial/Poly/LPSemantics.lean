import Poly.LPBase

namespace Poly.Face
open Finset Gap
variable {V : Type} [Fintype V] [DecidableEq V] {x : Mat V} {c : Mask V}
    {y : Col V → ℝ}

structure Describes (c : Mask V) (x : Mat V) : Prop where
  present : ∀ i j, c.present i j = true ↔ x i j ≠ 0
  high : ∀ i, c.high i = true ↔ 3 ≤ deg x i

omit [DecidableEq V] in
theorem Describes.low (h : Describes c x) (i : V) : c.high i = false ↔ deg x i < 3 := by
  rw [← not_le,← h.high]
  simp

def Bounds (y : Col V → ℝ) : Prop :=
  ∀ i, |deg (zpart y) i - 2| ≤ tpart y i ∧ tpart y i ≤ Fintype.card V

theorem base_iff (h : Describes c x) :
    (∀ i, holds y (baseRow (Fintype.card V) c i)) ↔
      PenaltyFeasible x (zpart y) ∧ Bounds y := by
  constructor
  · intro hy
    have non (i j : V) : 0 ≤ zpart y i j := by
      simpa [baseRow,holds] using hy (.inl ((i,j),0))
    have sym (i j : V) : zpart y i j ≤ zpart y j i := by
      simpa [baseRow,holds, sub_nonpos] using hy (.inl ((i,j),2))
    refine ⟨⟨non, fun i j => le_antisymm (sym i j) (sym j i), ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j
      simpa [baseRow,holds] using hy (.inl ((i,j),1))
    · intro i j hij
      apply le_antisymm _ (non i j)
      simpa [baseRow,holds,h.present,hij] using hy (.inl ((i,j),3))
    · intro i hi
      simpa [baseRow,holds,h.high,hi] using hy (.inr (.inl (i,4)))
    · intro i j k ij ik jk li lj lk
      simpa [baseRow,holds,ij,ik,jk,h.low,li,lj,lk] using hy (.inr (.inr (i,j,k)))
    intro i
    have h₁ := hy (.inr (.inl (i,2)))
    have h₂ := hy (.inr (.inl (i,3)))
    simp [holds,baseRow] at h₁ h₂
    refine ⟨abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩,?_⟩
    simpa [baseRow,holds] using hy (.inr (.inl (i,1)))
  rintro ⟨hz,hb⟩ (⟨⟨i,j⟩,a⟩|⟨i,a⟩|⟨i,j,k⟩)
  · fin_cases a
    · simpa [baseRow,holds] using hz.nonneg i j
    · simpa [baseRow,holds] using hz.capped i j
    · simp [baseRow,holds,hz.symm i j]
    by_cases he : x i j = 0
    · simp [baseRow,holds,h.present,he,hz.support i j he]
    simp [baseRow,holds,h.present,he]
  · obtain ⟨he,hcap⟩ := hb i
    have ht := (abs_nonneg _).trans he
    obtain ⟨hl,hu⟩ := abs_le.mp he
    fin_cases a
    · simpa [baseRow,holds] using ht
    · simpa [baseRow,holds] using hcap
    · simp [baseRow,holds]; linarith only [hu]
    · simp [baseRow,holds]; linarith only [hl]
    by_cases hi : 3 ≤ deg x i
    · simpa [baseRow,holds,h.high,hi] using hz.high i hi
    simp [baseRow,holds,h.high,hi]
  · rw [baseRow]
    split
    · rename_i hh
      simpa [holds] using hz.tri i j k hh.1 hh.2.1 hh.2.2.1 ((h.low i).mp hh.2.2.2.1)
        ((h.low j).mp hh.2.2.2.2.1) ((h.low k).mp hh.2.2.2.2.2)
    simp [holds]
end Poly.Face
