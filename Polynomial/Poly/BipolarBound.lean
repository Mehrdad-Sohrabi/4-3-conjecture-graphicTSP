import Poly.BipolarSetup
namespace Poly.Pathway
open Poly.Layout GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
variable {α : Type} {e : α ↪ List Bool} {p : α → Bipolar.Task} {a : α → Input}
    {s : α → Table} {x y : α → ℕ}

@[fun_prop] theorem touches_time (hs : ComputableInPolyTime s e ET)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => touches (s t) (x t)) e encBool := by
  unfold touches
  fun_prop

@[fun_prop] theorem across_time (hp : ComputableInPolyTime p e Bipolar.ED)
    (hs : ComputableInPolyTime s e ET)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => across (p t) (s t) (x t) (y t)) e encBool := by
  unfold across
  fun_prop

@[fun_prop] theorem cand_time (ha : ComputableInPolyTime a e EPath)
    (hs : ComputableInPolyTime s e ET) :
    ComputableInPolyTime (fun t => cand (a t) (s t)) e ET := by
  unfold cand
  fun_prop

theorem advance_time : ComputableInPolyTime
    (fun t : (Input × Table) × Link => advance t.1.1 t.1.2 t.2)
    (encPair (encPair EPath ET) EK) ET := by
  unfold advance
  dsimp only
  fun_prop

theorem extend_time : ComputableInPolyTime
    (fun t : Input × Table => extend t.1 t.2) (encPair EPath ET) ET := by
  have hh : ComputableInPolyTime (fun t : Input × Table => start t.1 t.2)
      (encPair EPath ET) ET := by unfold start; fun_prop
  refine foldl_bounded (step:=advance) (fst EPath ET) (fst EPath ET).snd' hh advance_time
    (fun x _ s => s.Sublist x.1.2) (fun _ => List.filter_sublist)
    (fun _ _ _ _ _ _ => List.filter_sublist) 1 1 ?_
  intro x l s _ h
  have h₁ := Prune.length_encList_le_of_sublist EK h
  have h₂ := length_le_encPair_right Bipolar.ED ET x.1
  have h₃ := length_le_encPair_left EPath ET x
  simp only [pow_one,one_mul]
  exact h₁.trans (h₂.trans (h₃.trans (Nat.le_succ _)))

theorem machine : RunsInPolyTime (encPair EPath ET) ET
    (fun t : Input × Table => extend t.1 t.2) :=
  runsInPolyTime_of_computableInPolyTime extend_time

end Poly.Pathway
