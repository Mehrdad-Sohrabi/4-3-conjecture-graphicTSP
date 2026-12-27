import Poly.CouplePhysical
import Poly.Finish

/-! # Keeping only the odd edge set
In a unit-cost graph the cheapest connected recovery of an edge parity
pattern uses two copies per edge of a spanning tree of the quotient.
This works for arbitrary nonnegative integral witnesses and allows the
rounding proof to choose doubled edges noncomputably. -/
namespace Poly.Repair
open GraphicTSP GraphicTSP.MGraph
variable {H : MGraph} {m : H.Edge → ℕ} {F : List Bool}

theorem lower (hc : H.ConnectedBy (fun e => 0 < m e)) :
    H.size (H.ind (H.oddPart m)) + 2 * H.numClasses (H.oddPart m) ≤ H.size m + 2 := by
  let q := fun e => m e / 2
  let A := Finset.univ.filter fun e => 0 < q e
  have hq : H.ind (H.oddPart m) + 2 • q = m := ind_oddPart_add_two_smul m
  have hsize := congrArg H.size hq
  rw [size_add,size_smul] at hsize
  have hc' : H.ConnectedBy (fun e => H.oddPart m e = true ∨ e ∈ A) := by
    intro u hu v hv
    refine (hc u hu v hv).mono ?_
    intro e he
    simp [A,q,oddPart]
    omega
  have h1 : H.numClasses (H.oddPart m) ≤ 1 + H.size q :=
    (numComponents_le_add (G:=H) (fun e => H.oddPart m e = true) A).trans
      (Nat.add_le_add hc'.numComponents_le_one (card_support_le_size q))
  omega

theorem repair (hw : H.WF) (hc : H.IsConnected) (hn : 1 ≤ H.card)
    (ht : H.IsTour m) (he : H.bits F = H.oddPart m) :
    H.IsTour (H.mult (H.tourOfCover F)) ∧ (H.tourOfCover F).sum ≤ H.size m := by
  constructor
  · apply isTour_tourOfCover_of_even hw hc
    intro v hv
    rw [he]
    have h := ht.1 v hv
    rw [← ind_oddPart_add_two_smul m,degOf_add,degOf_smul] at h
    exact (Nat.even_add.mp h).mpr (even_two_mul _)
  have h := Coupling.Physical.cost_formula hw hc hn (true,F)
  change (H.tourOfCover F).sum + 2 = H.size (H.ind (H.bits F)) + 2 * H.numClasses (H.bits F) at h
  rw [he] at h
  have h' := lower ht.2
  omega

theorem optimal (hw : H.WF) (hc : H.IsConnected) (hn : 1 ≤ H.card)
    (he : H.bits F = H.oddPart m)
    (ht : H.IsTour m) :
    H.IsTour (H.mult (H.tourOfCover F)) ∧
    H.oddPart (H.mult (H.tourOfCover F)) = H.bits F ∧
    ∀ t, H.IsTour t → H.oddPart t = H.bits F → (H.tourOfCover F).sum ≤ H.size t :=
  ⟨(repair hw hc hn ht he).1, Coupling.Physical.keeps_bits H (true,F),
    fun _ ht' he' => (repair hw hc hn ht' he'.symm).2⟩

end Poly.Repair
