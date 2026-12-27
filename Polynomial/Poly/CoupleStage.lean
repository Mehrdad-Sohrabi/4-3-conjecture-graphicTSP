import Poly.CoupleMachine

/-! # Polynomial-time certificates for one greedy step -/

namespace Poly.Coupling.Machine
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {input : β ↪ List Bool}

theorem projections : ComputableInPolyTime (fun x : Cell α => (x.value,x.mass))
    (encCell enc) (encPair enc encNat) := .of_eq (fun _ => rfl)

theorem make : ComputableInPolyTime (fun x : α × ℕ => Cell.mk x.1 x.2)
    (encPair enc encNat) (encCell enc) := .of_eq (fun _ => rfl)

@[fun_prop]
theorem value_time {x : β → Cell α} (h : ComputableInPolyTime x input (encCell enc)) :
    ComputableInPolyTime (fun b => (x b).value) input enc :=
  ((fst _ _).comp projections).comp h

@[fun_prop]
theorem mass_time {x : β → Cell α} (h : ComputableInPolyTime x input (encCell enc)) :
    ComputableInPolyTime (fun b => (x b).mass) input encNat :=
  ((snd _ _).comp projections).comp h

@[fun_prop]
theorem make_time {x : β → α} {y : β → ℕ} (hx : ComputableInPolyTime x input enc)
    (hy : ComputableInPolyTime y input encNat) :
    ComputableInPolyTime (fun b => Cell.mk (x b) (y b)) input (encCell enc) :=
  make.comp (hx.prod hy)

theorem spend_time {x : β → Cell α} {xs : β → Rows α} {m : β → ℕ}
    (hx : ComputableInPolyTime x input (encCell enc))
    (hxs : ComputableInPolyTime xs input (encList (encCell enc)))
    (hm : ComputableInPolyTime m input encNat) :
    ComputableInPolyTime (fun b => spend (x b) (xs b) (m b)) input (encList (encCell enc)) := by
  have he := mass_time hx
  have hu := make_time (value_time hx) (binary_sub' he hm)
  exact ComputableInPolyTime.ite_decide (binary_le' he hm) hxs
    ((ComputableInPolyTime.cons _).comp (hu.prod hxs))

theorem front_time {xs : β → Rows Tag} (h : ComputableInPolyTime xs input (encList encR)) :
    ComputableInPolyTime (fun b => front (xs b)) input encR :=
  GraphicTSP.PolyTime.headD' _ h

theorem state_time : ComputableInPolyTime (fun ys : Rows Tag => ys.map (fun x => x.value.1))
    (encList encR) (encList encNat) := by
  unfold encR encTag
  polytime

theorem marked_time {xs : β → Rows Tag} {k : β → ℕ}
    (h : ComputableInPolyTime xs input (encList encR)) (hk : ComputableInPolyTime k input encNat) :
    ComputableInPolyTime (fun b => marked (k b) (xs b)) input encUnary :=
  idxOfWithInput (state_time.comp h) hk

theorem stage_time : ComputableInPolyTime stage encState encState := by
  have hxy := fst encIn encOut
  have hout := snd encIn encOut
  have hx := (fst (encList encR) (encList encR)).comp hxy
  have hy := (snd (encList encR) (encList encR)).comp hxy
  have xu := front_time hx
  have j := marked_time hy ((fst _ _).comp (value_time xu))
  have hz := listDropWithInput hy j
  have yu := front_time hz
  have hxv := mass_time xu
  have hyv := mass_time yu
  have m := ComputableInPolyTime.ite_decide (binary_le' hxv hyv) hxv hyv
  have ht := (listAppend encR).comp ((listTakeWithInput hy j).prod (GraphicTSP.PolyTime.tail' hz))
  have hx' := spend_time xu (GraphicTSP.PolyTime.tail' hx) m
  have hy' := spend_time yu ht m
  have ho' := make_time ((value_time xu).prod (value_time yu)) m
  have hu := (ComputableInPolyTime.cons encO).comp (ho'.prod (const []))
  have hv := (listAppend encO).comp (hout.prod hu)
  exact ComputableInPolyTime.ite (GraphicTSP.PolyTime.isEmpty' hx) id'
    (ComputableInPolyTime.ite (GraphicTSP.PolyTime.isEmpty' hz) id' ((hx'.prod hy').prod hv))

theorem advance_time : ComputableInPolyTime advance encState encState :=
  (funext stage_eq) ▸ stage_time

end Poly.Coupling.Machine
