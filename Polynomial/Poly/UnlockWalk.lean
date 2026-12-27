import Poly.PrismLift
import Poly.LayoutCore

/-! # Deterministic tracing from one endpoint of an arm.
The trace follows the sole non-backtracking choice, stopping at
the target or after as many steps as there are input vertices. -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching
open Turing.MultiTapeTM ComputableInPolyTime Poly.PrismCost Poly.Trim

abbrev Route := Rows × ℕ × ℕ
abbrev ERoute := encPair ER encE

def onward (r : Route) (w : List Edge) :=
  let h := w.headD (r.2.1,r.2.1)
  let vs := (List.range r.1.length).filter fun j => (row r.1 h.2).contains j && j != h.1
  if h.2 = r.2.2 then w else (h.2,vs.headD 0) :: w

def seek (r : Route) := ((onward r)^[r.1.length] []).reverse
def arm (r : Route) : Arm := (r.2,(seek r).headD (0,0),(seek r).tail)

theorem onward_time : ComputableInPolyTime (fun p : Route × List Edge => onward p.1 p.2)
    (encPair ERoute encEdges) encEdges := by
  unfold onward ERoute ER EL encE encEdges
  dsimp only
  polytime

theorem width (r : Route) (k : ℕ) :
    let w := (onward r)^[k] []
    w.length ≤ k ∧ ∀ a ∈ w, a.1 ≤ r.1.length + r.2.1 ∧ a.2 ≤ r.1.length + r.2.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let w := (onward r)^[k] []
    let h := w.headD (r.2.1,r.2.1)
    have ht : h.2 ≤ r.1.length + r.2.1 := by
      have hv : ∀ a ∈ w, a.2 ≤ r.1.length + r.2.1 := fun a ha => (ih.2 a ha).2
      unfold h
      cases hw : w with
      | nil => simp
      | cons e l => exact hv e (hw.symm ▸ List.mem_cons_self)
    let vs := (List.range r.1.length).filter fun j => (row r.1 h.2).contains j && j != h.1
    have hn : vs.headD 0 ≤ r.1.length + r.2.1 := by
      have hv : ∀ a ∈ vs, a < r.1.length := fun _ ha =>
        List.mem_range.mp (List.mem_filter.mp ha).1
      cases hw : vs with
      | nil => exact Nat.zero_le _
      | cons e l => exact (hv e (hw.symm ▸ List.mem_cons_self)).le.trans (Nat.le_add_right _ _)
    rw [Function.iterate_succ_apply']
    change (onward r w).length ≤ _ ∧ ∀ a ∈ onward r w, _
    unfold onward
    dsimp only
    split
    · exact ⟨ih.1.trans (Nat.le_succ _),ih.2⟩
    exact ⟨Nat.succ_le_succ ih.1,List.forall_mem_cons.mpr ⟨⟨ht,hn⟩,ih.2⟩⟩

theorem seek_time : ComputableInPolyTime seek ERoute encEdges := by
  have hl : ComputableInPolyTime (fun r : Route => r.1.length) ERoute encUnary := by
    unfold ERoute ER EL; polytime
  have hb : ComputableInPolyTime (fun r : Route => r.1.length * (6 * (r.1.length+r.2.1) + 3))
      ERoute encUnary := by
    unfold ERoute ER EL encE;polytime
  have hi : ComputableInPolyTime (fun r : Route => (onward r)^[r.1.length] []) ERoute encEdges :=
    iterateWith (step:=onward) (par:=id) id' hl (const []) onward_time hb.polyBounded
      (fun r k hk => length_encList_dart_le _ (width r k).2 ((width r k).1.trans hk))
  exact (show ComputableInPolyTime (fun w : List Edge => w.reverse) encEdges encEdges by
    unfold encEdges;polytime).comp hi

theorem arm_time : ComputableInPolyTime arm ERoute encArm := by
  have h : ComputableInPolyTime (fun z : Route × List Edge =>
      (z.1.2,z.2.headD (0,0),z.2.tail)) (encPair ERoute encEdges) encArm := by
    unfold ERoute encEdges encArm encE;polytime
  exact h.comp (id'.prod seek_time)

theorem arm_machine : RunsInPolyTime ERoute encArm arm :=
  runsInPolyTime_of_computableInPolyTime arm_time

end Poly.Unlock
