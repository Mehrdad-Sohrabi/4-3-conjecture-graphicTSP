import Poly.CoupleStackFold

/-! # Turing-machine time for the whole postfix evaluator -/

namespace Poly.Coupling.Stack
open Poly.Splits Machine GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime
variable {α ι : Type} {op : ι → Join α} {u : ι ↪ List Bool} {e : α ↪ List Bool}

structure Procedures (op : ι → Join α) (u : ι ↪ List Bool) (e : α ↪ List Bool) : Prop where
  left : ComputableInPolyTime (fun x : ι × α => (op x.1).left x.2) (encPair u e) encNat
  right : ComputableInPolyTime (fun x : ι × α => (op x.1).right x.2) (encPair u e) encNat
  splice : ComputableInPolyTime (fun x : ι × α × α => (op x.1).splice x.2)
    (encPair u (encPair e e)) e

theorem Procedures.reduce_time (h : Procedures op u e) :
    ComputableInPolyTime (fun x : Store α × ι => reduce op x.1 x.2)
      (encPair (encStore e) u) (encStore e) := by
  have hs := fst (encStore e) u
  have hi := snd (encStore e) u
  have p := GraphicTSP.PolyTime.headD' empty (GraphicTSP.PolyTime.tail' hs)
  have q := GraphicTSP.PolyTime.headD' empty hs
  have hf := (hi.comp (fst _ e)).prod (snd _ _)
  have hj := couple_with_input (left:=fun x : Store α × ι => (op x.2).left)
    (right:=fun x : Store α × ι => (op x.2).right) p q (h.left.comp hf) (h.right.comp hf)
  have hz := map_time (f:=fun x : Store α × ι => (op x.2).splice) hj
    (h.splice.comp ((hi.comp (fst _ _)).prod (snd _ _)))
  exact (ComputableInPolyTime.cons _).comp (hz.prod
    (GraphicTSP.PolyTime.tail' (GraphicTSP.PolyTime.tail' hs)))

theorem Procedures.next_time (h : Procedures op u e) :
    ComputableInPolyTime (fun x : Store α × Instr ι α => next op x.1 x.2)
      (encPair (encStore e) (encInstr u e)) (encStore e) := by
  have hs := fst (encStore e) (encInstr u e)
  have ha := snd (encStore e) (encInstr u e)
  have hp := (ComputableInPolyTime.cons _).comp (((snd _ _).comp ha).prod hs)
  exact optionElimWithInput (body:=fun (x : Store α × Instr ι α) i => reduce op x.1 i)
    ((fst _ _).comp ha) hp (h.reduce_time.comp ((hs.comp (fst _ _)).prod (snd _ _)))

theorem Procedures.step_time (h : Procedures op u e) :
    ComputableInPolyTime (fun x : (ℕ × Store α) × Instr ι α => step op e x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encStore e)) (encInstr u e)) (encStore e) := by
  have hs := fst (encPair encUnary (encStore e)) (encInstr u e)
  have ht := h.next_time.comp (((snd _ _).comp hs).prod (snd _ _))
  have hz : ComputableInPolyTime (fun n => n * atom n) encUnary encUnary := by
    unfold atom
    polytime
  have hk := hz.comp ((fst _ _).comp hs)
  exact ComputableInPolyTime.ite_decide (unary_le' ((encoding_length _).comp ht) hk) ht (const [])

theorem step_bound (op : ι → Join α) (e : α ↪ List Bool) (n : ℕ)
    (s : Store α) (a : Instr ι α) :
    (encStore e (step op e n s a)).length ≤ n * atom n := by
  simp only [step]
  split
  · assumption
  simp [encStore]

theorem Procedures.execute_time (h : Procedures op u e) :
    ComputableInPolyTime (execute op u e) (encTape u e) (encLaw e) := by
  have hs : ComputableInPolyTime (fun t => t.foldl (step op e (encTape u e t).length) [])
      (encTape u e) (encStore e) := by
    refine foldl_bounded (step:=step op e) (encoding_length (encTape u e)) id' (const [])
      h.step_time (fun t _ s => (encStore e s).length ≤
        (encTape u e t).length * atom (encTape u e t).length)
      (by simp [encStore]) (fun _ _ _ _ _ _ => step_bound _ _ _ _ _) 16 3 ?_
    intro t l s _ hsize
    refine hsize.trans ?_
    rw [atom]
    ring_nf
    omega
  exact GraphicTSP.PolyTime.headD' empty hs

theorem Procedures.machine (h : Procedures op u e) :
    RunsInPolyTime (encTape u e) (encLaw e) (execute op u e) :=
  runsInPolyTime_of_computableInPolyTime h.execute_time

end Poly.Coupling.Stack
