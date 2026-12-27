import Poly.CoupleGate
import Poly.CoupleSelection
import Poly.CoupleEncode
import GraphicTSP.Found.PolyTime.EvenCover

/-! # Uniform multi-tape time bounds for building and scanning witnesses -/

namespace Poly.Coupling.Physical
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime Machine

variable {σ : Type}
abbrev encFlags (e : σ ↪ List Bool) := encPair e (encList encBool)
abbrev encWitness (e : σ ↪ List Bool) := encPair e (encList encUnary)
abbrev encIssue (e : σ ↪ List Bool) := encPair encMGraph (encLaw (encFlags e))

theorem cost_time (e : σ ↪ List Bool) :
    ComputableInPolyTime cost (encWitness e) encNat :=
  unary_to_binary.comp (Matching.sum' (snd _ _))

theorem build_time (e : σ ↪ List Bool) :
    ComputableInPolyTime (fun x : MGraph × Law (Flags σ) => x.2.map (build x.1))
      (encIssue e) (encLaw (encWitness e)) := by
  have h := snd (encIssue e) (encFlags e)
  have g := (fst _ _).comp (fst (encIssue e) (encFlags e))
  exact map_time (f:=fun x : MGraph × Law (Flags σ) => build x.1) (snd _ _)
    (((fst _ _).comp h).prod (tourOfCover' g ((snd _ _).comp h)))

abbrev encD := encWitness encBool
abbrev encDummy := encOption (encPair encD encD)
abbrev encHub (e : Fin 3 ↪ List Bool) :=
  encOption (encPair (encWitness e) (encPair (encWitness e) (encWitness e)))

theorem dummy_result_time : ComputableInPolyTime
    (fun x : MGraph × Law (Flags Bool) => dummyResult x.1 x.2) (encIssue encBool) encDummy :=
  (dummy_time (fst _ _) (cost_time encBool)).comp (build_time encBool)

theorem hub_result_time (e : Fin 3 ↪ List Bool) : ComputableInPolyTime
    (fun x : MGraph × Law (Flags (Fin 3)) => hubResult x.1 x.2) (encIssue e) (encHub e) :=
  (hub_time (fst _ _) (cost_time e)).comp (build_time e)

theorem dummy_machine : RunsInPolyTime (encIssue encBool) encDummy
    (fun x => dummyResult x.1 x.2) :=
  runsInPolyTime_of_computableInPolyTime dummy_result_time

theorem hub_machine (e : Fin 3 ↪ List Bool) : RunsInPolyTime (encIssue e) (encHub e)
    (fun x => hubResult x.1 x.2) :=
  runsInPolyTime_of_computableInPolyTime (hub_result_time e)

end Poly.Coupling.Physical
