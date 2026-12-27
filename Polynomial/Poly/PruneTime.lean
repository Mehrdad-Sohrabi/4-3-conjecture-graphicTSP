import Poly.Prune
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import GraphicTSP.Found.PolyTime.Basic
import GraphicTSP.PolyTime

/-! # Turing-machine bound for deletion of redundant links -/
namespace Poly.Prune
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev ERows := encList (encList encUnary)
abbrev EIn := encPair ERows (encList encUnary)

-- Adapted from BSS, GraphicTSP/Block/NetThirds.lean.
theorem length_encList_le_of_sublist {α : Type} (e : α ↪ List Bool) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (encList e l₁).length ≤ (encList e l₂).length := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [encList_cons, List.length_append]; omega
  | cons_cons a _ ih => simp only [encList_cons, List.length_append]; omega

theorem step_time : ComputableInPolyTime
    (fun p : (Rows × List ℕ) × ℕ => step p.1.1 p.1.2 p.2)
    (encPair EIn encUnary) (encList encUnary) := by
  have hs : ComputableInPolyTime (fun p : (Rows × List ℕ) × ℕ =>
      p.1.2.filter fun a => a != p.2) (encPair EIn encUnary) (encList encUnary) := by
    unfold EIn ERows
    polytime
  have hh : ComputableInPolyTime (fun p : (Rows × List ℕ) × ℕ =>
      hits p.1.1 (p.1.2.filter fun a => a != p.2)) (encPair EIn encUnary) encBool := by
    unfold hits
    refine allWithInput (fst EIn encUnary).fst' ?_
    refine anyWithInput (snd _ _) ?_
    exact contains (hs.comp ((fst _ _).comp (fst _ _))) (snd _ _)
  exact ComputableInPolyTime.ite hh hs (fst EIn encUnary).snd' 

theorem prune_time : ComputableInPolyTime prune EIn (encList encUnary) := by
  refine foldl_bounded (step:=step) (fst ERows (encList encUnary))
    (snd _ _) (snd _ _) step_time (fun x _ s => s.Sublist x.2)
    (fun _ => List.Sublist.refl _) (fun x _ s v _ h => (shrink x.1 s v).trans h)
    1 1 ?_
  intro x l s _ h
  have h₁ := length_encList_le_of_sublist encUnary h
  have h₂ := length_le_encPair_right ERows (encList encUnary) x
  simp only [pow_one, one_mul]
  exact h₁.trans (h₂.trans (Nat.le_succ _))

theorem prune_machine : RunsInPolyTime EIn (encList encUnary) prune :=
  runsInPolyTime_of_computableInPolyTime prune_time

end Poly.Prune
