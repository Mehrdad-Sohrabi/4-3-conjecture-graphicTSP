import Gap.Unsplit
import Gap.Exceptional
import Gap.Prepare

/-! # The cover lemma (Section 4)
No rounding statement is required. All data are on the original host.
-/
namespace Gap
open Finset Slots
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

theorem cover_lemma (hn : 4 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x) :
    ∃ C : Cover G, (C.defect : ℝ) ≤ 2 * (cost x - Fintype.card V) := by
  obtain ⟨z,hz,hb⟩ := exists_half_optimal hn hx hc
  have hu : Unsplit z := fun i => by rcases hz.frac_degree i with h|h <;> omega
  have ho : NoObstruction x z := fun _ _ _ => no_obstruction hz hu
  obtain ⟨d,hd⟩ := simultaneous (hz.cycles hu) (hz.rings_rigid hu) x
  obtain ⟨A,hA⟩ := Change.prepare hz hu hd hx ho
  obtain ⟨C,hC⟩ := A.cover hx
  exact ⟨C,hC.trans (hA.le.trans hb)⟩

theorem zero_defect (hn : 4 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x)
    (ht : cost x = Fintype.card V) : ∃ C : Cover G, C.defect = 0 := by
  obtain ⟨C,hC⟩ := cover_lemma hn hx hc
  exact ⟨C,by simpa [ht] using hC⟩

end
end Gap
