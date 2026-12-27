import Poly.PlainCode
namespace Poly.Plain
open Poly.Layout Poly.Pathway Trim GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
variable {α : Type} {e : α ↪ List Bool} {d : α → Record} {q : α → ℕ}
    {z : α → Layout.Pair} {u : α → Work} {j : α → Job}

theorem bnot_time {g : α → Bool} (h : ComputableInPolyTime g e encBool) :
    ComputableInPolyTime (fun x => !(g x)) e encBool := by fun_prop

theorem left_time (hd : ComputableInPolyTime d e ERecord)
    (hq : ComputableInPolyTime q e encUnary) (hz : ComputableInPolyTime z e Layout.EP) :
    ComputableInPolyTime (fun t => leader (d t) (z t).1 + 2 == q t ||
      leader (d t) (z t).2 + 2 == q t) e encBool := by fun_prop

@[fun_prop] theorem spares_time (hu : ComputableInPolyTime u e EW)
    (hj : ComputableInPolyTime j e EJ) :
    ComputableInPolyTime (fun x => spares (u x) (j x)) e EE := by
  have h := hu.comp (fst e Layout.EP)
  have hi := hj.comp (fst e Layout.EP)
  have hz := snd e Layout.EP
  have hd := h.fst'.snd'
  have h₁ := left_time hd hi.fst' hz
  have h₂ := active_time hd h.snd'.fst' h.snd'.snd'.fst' hz
  refine filterWithInput (encA:=Layout.EP) (list:=fun x => exterior (u x).1) (test:=fun x (z : Layout.Pair) =>
    ((leader (u x).1.2 z.1 + 2 == (j x).1 || leader (u x).1.2 z.2 + 2 == (j x).1) &&
      !(active (u x).1.2 (u x).2.1 (u x).2.2.1 z)) && apartPt (u x).1.2 (j x) z)
    (exterior_time.comp hu.fst') ?_
  exact (bool_and' (bool_and' h₁ (bnot_time h₂)) (apart_time hd hi hz))

@[fun_prop] theorem instant_time (hu : ComputableInPolyTime u e EW)
    (hj : ComputableInPolyTime j e EJ) :
    ComputableInPolyTime (fun x => instant (u x) (j x)) e encBool := by
  have hq : ComputableInPolyTime (fun x => (j x).1 - 2) e encUnary := by fun_prop
  have hd := hu.fst'.snd'
  have ht := row_time (fibers_time.comp hd) hq
  have hb := balanced_time (hostRows_time.comp hu.fst'.fst') ht
    (pin_time hd hj.fst' hj.snd'.fst'.fst') (pin_time hd hj.fst' hj.snd'.snd'.fst')
  exact bool_or' (bnot_time (ordinary_time hd hq)) (bnot_time hb)

end Poly.Plain
