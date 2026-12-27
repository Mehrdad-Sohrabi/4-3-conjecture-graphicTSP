import Poly.ArcRunMenu
/-! # Agreement of the computed entries with the abstract gate matrices -/
namespace Poly.ArcRun
open Poly.Trim Gap Gap.Circle Finset
open scoped Classical
variable {n : ℕ}

theorem physical_entry (m : Fin n → ℕ) (i j : Fin n) :
    physical m i j =
      (if j.val = jump n i.val then m i else 0) +
      (if i.val = jump n j.val then m j else 0) := by
  unfold physical Labelled.matrix
  rw [sum_add_distrib,sum_eq_single i,sum_eq_single j]
  · simp only [id_eq,ite_true,jump,← Circle.step_val,Fin.val_inj]
  · intro a _ h
    simp [h.symm]
  · simp
  · intro a _ h
    simp [h.symm]
  · simp

variable [NeZero n] {x k y : Fin n}

theorem arc_entries (hk : 0 < k) :
    ∃ t : Fin n, ∀ i j : Fin n,
      entry ((t.val,k.val),0,0) n i.val j.val = physical (gate 0 k true) i j := by
  let t := (arc_nonempty 0 k).choose
  have hh : takeOne (arc 0 k) = {t} := dite_eq_left (arc_nonempty _ _)
  have hw (i : Fin n) : loads ((t.val,k.val),0,0) i.val = gate 0 k true i := by
    simp only [gate,gateSet,ite_true,use,hh,mem_singleton]
    simp only [arc,hk,ite_true,mem_Ico,
      Fin.zero_le,true_and,loads,Fin.lt_def,Fin.val_inj]
  refine ⟨t,fun i j => ?_⟩
  rw [physical_entry,entry,hw,hw]
  simp [addChord]

def bit (r : Bool) : ℕ := if r then 1 else 2

theorem chord_load (hx : 0 < x) (hy : 0 < y) (r : Bool) (i : Fin n) :
    loads ((x.val,k.val),y.val,bit r) i.val = steps x k y r i := by
  have hx' : x.val ≠ 0 := by omega
  have hy' : y.val ≠ 0 := by omega
  have hx₁ : (i = (finRotate n).symm x) ↔ i.val+1 = x.val := by
    rw [← Fin.val_inj,prev_val,ite_eq_right hx']
    omega
  have hy₁ : (i = (finRotate n).symm y) ↔ i.val+1 = y.val := by
    rw [← Fin.val_inj,prev_val,ite_eq_right hy']
    omega
  cases r <;>
    simp only [steps,use,chosen,omitPair,Bool.false_eq_true,ite_false,ite_true,
      mem_compl,mem_insert,mem_singleton,chosen_mem,hx₁,hy₁,loads,bit,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Fin.val_inj,
      Fin.lt_def,Fin.le_def,ite_not,show (2:ℕ) ≠ 0 by decide,
      show (2:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide]

theorem chord_entries (hx : 0 < x) (hy : 0 < y) (r : Bool) (i j : Fin n) :
    entry ((x.val,k.val),y.val,bit r) n i.val j.val = withChord x k y r i j := by
  rw [entry,withChord,physical_entry,chord_load hx hy,chord_load hx hy]
  cases r <;> simp [addChord,bit,link,Labelled.matrix,Fin.val_inj]

end Poly.ArcRun
