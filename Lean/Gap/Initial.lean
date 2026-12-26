import Gap.Cover
import Gap.Half
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Passing from the unsplit optimum to rings and unit edges -/
noncomputable section
namespace Gap
open Finset Slots Incidence
open scoped Classical
variable {V : Type} [Fintype V] {x z : V → V → ℝ}

def Unsplit (z : V → V → ℝ) : Prop := ∀ i, (fracRow z i).card ≤ 2

def layer (z : V → V → ℝ) (r : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ z i j = r ∧ z j i = r
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def halves (z : V → V → ℝ) := layer z (1 / 2)
def ones (z : V → V → ℝ) := layer z 1

theorem HalfOptimal.half_adj (hz : HalfOptimal x z) {i j : V} :
    (halves z).Adj i j ↔ z i j = 1 / 2 := by
  refine ⟨fun h => h.2.1, fun h => ⟨?_,h,by rw [hz.symm,h]⟩⟩
  rintro rfl
  rw [hz.diagonal] at h
  norm_num at h

theorem HalfOptimal.frac_adj (hz : HalfOptimal x z) {i j : V} :
    (halves z).Adj i j ↔ Frac (z i j) := by
  rw [hz.half_adj]
  exact ⟨fun h => by rw [h]; norm_num [Frac], hz.half _ _⟩

theorem HalfOptimal.frac_neigh (hz : HalfOptimal x z) (i : V) :
    neigh (halves z) i = fracRow z i := by
  ext
  simp [hz.frac_adj]

theorem HalfOptimal.cycles (hz : HalfOptimal x z) (hn : Unsplit z) (i : V) :
    (neigh (halves z) i).card = 0 ∨ (neigh (halves z) i).card = 2 := by
  rw [hz.frac_neigh]
  have := all_slots hz.toPenaltyOptimal hz.diagonal i
  have := hn i
  omega

theorem HalfOptimal.rings_rigid (hz : HalfOptimal x z) (hn : Unsplit z) :
    Rigid (halves z) := by
  intro d hd hf hr
  have hs (i j : V) (h : ¬ Frac (z i j)) : d i j = 0 := hf i j (mt hz.frac_adj.mp h)
  refine hz.pair_rigid hd hs ?_
  intro i s hsi
  have he : s = fracRow z i := eq_of_subset_of_card_le (row_blocks hsi).1
    ((hn i).trans ((hz.paired i).2 s hsi).1.ge)
  rw [he, ← restrict_row hs]
  exact hr i

theorem HalfOptimal.unsplit_of_row (hz : HalfOptimal x z)
    (h : ∀ i, (rows x z i).card ≠ 2) : Unsplit z := by
  intro i
  have := all_slots hz.toPenaltyOptimal hz.diagonal i
  have := hz.atMostTwo i
  have := h i
  omega

end Gap
