import Poly.CoupleRaw
import GraphicTSP.Found.PolyTime.Basic
import GraphicTSP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # A uniform multi-tape machine for one-ring repair

All labels and all edge multiplicities have binary encodings. Its
running time is polynomial on arbitrary lists, including malformed ones.
-/

namespace Poly.Coupling.Ring
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev encRow := encPair (encPair encNat encNat) encNat
abbrev encRaw := encList encRow
abbrev encTerm := encPair encNat (encPair encNat encNat)
abbrev encResult := encPair encRaw encRaw
abbrev encRequest := encPair encResult encTerm

theorem put_time : ComputableInPolyTime (fun x : (ℕ × ℕ) × Row => put x.1.1 x.1.2 x.2)
    (encPair (encPair encNat encNat) encRow) encRow := by
  unfold put encRow
  polytime

theorem takeOff_time : ComputableInPolyTime (fun x : (ℕ × ℕ) × Row => takeOff x.1.1 x.1.2 x.2)
    (encPair (encPair encNat encNat) encRow) encRow := by
  unfold takeOff encRow
  polytime

theorem trim_time : ComputableInPolyTime (fun x : ℕ × Row => trim x.1 x.2)
    (encPair encNat encRow) encRow := by
  unfold trim encRow
  polytime

theorem sumRaw_time : ComputableInPolyTime sumRaw encRaw encNat := by
  unfold sumRaw
  exact binary_sum.comp (mapWithInput (f:=fun _ => Prod.snd) id'
    ((snd _ _).comp (snd _ _)))

theorem prefer_time : ComputableInPolyTime (fun x : Raw × Raw => prefer x.1 x.2)
    encResult encRaw :=
  ComputableInPolyTime.ite_decide
    (binary_le' (sumRaw_time.comp (fst _ _)) (sumRaw_time.comp (snd _ _)))
    (fst _ _) (snd _ _)

abbrev encReact := encPair encRaw (encPair encNat encNat)

theorem has_time : ComputableInPolyTime (fun x : Raw × ℕ × ℕ => has x.1 x.2.1 x.2.2)
    encReact encBool := by
  unfold has
  refine anyWithInput (fst _ _) ?_
  exact bool_and' (((fst _ _).comp (snd _ _)).decide_eq' ((snd _ _).comp (fst _ _)))
    (binary_lt' (const 0) ((snd _ _).comp (snd _ _)))

theorem react_time : ComputableInPolyTime (fun x : Raw × ℕ × ℕ => react x.1 x.2.1 x.2.2)
    encReact encRaw := by
  have hm := fst encRaw (encPair encNat encNat)
  have ht := snd encRaw (encPair encNat encNat)
  have hx := (ht.comp (fst encReact encRow)).prod (snd _ _)
  have htrim := mapWithInput (f:=fun z : Raw × ℕ × ℕ => trim z.2.2) hm
    (trim_time.comp ((((snd _ _).comp ht).comp (fst encReact encRow)).prod (snd _ _)))
  exact ComputableInPolyTime.ite has_time
    (mapWithInput (f:=fun z : Raw × ℕ × ℕ => takeOff z.2.1 z.2.2) hm (takeOff_time.comp hx))
    (mapWithInput (f:=fun z : Raw × ℕ × ℕ => put z.2.1 z.2.2) htrim (put_time.comp hx))

theorem program_time : ComputableInPolyTime program encRequest encResult := by
  have hm := fst encResult encTerm
  have hc := (fst _ _).comp hm
  have ho := (snd _ _).comp hm
  have hs := snd encResult encTerm
  have hp := (fst _ _).comp hs
  have ha := (fst _ _).comp ((snd _ _).comp hs)
  have hq := (snd _ _).comp ((snd _ _).comp hs)
  have hr := mapWithInput (f:=fun z : Request => put z.2.1 z.2.2.2) ho
    (put_time.comp (((hp.prod hq).comp (fst _ _)).prod (snd _ _)))
  have ht := prefer_time.comp (hc.prod hr)
  exact ht.prod (react_time.comp (ht.prod (hp.prod ha)))

theorem program_machine : RunsInPolyTime encRequest encResult program :=
  runsInPolyTime_of_computableInPolyTime program_time

end Poly.Coupling.Ring
