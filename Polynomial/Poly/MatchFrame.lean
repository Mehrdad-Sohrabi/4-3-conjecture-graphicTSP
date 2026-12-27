import Poly.MatchMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-! # Updating the min-cut LP batch from fresh rational edge capacities

The inequality matrix for each pair depends only on graph labels.
A static table records the edge index or constant at every objective
position. No optimal solution or matching is part of this table.
-/
namespace Poly.Matching.Batch
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime Cslib.Complexity

abbrev Frame := ((List ℕ × ℕ) × List (ℕ × List LinearInequality)) ×
  Mask × List (ℕ × ℕ) × List (Bool × ℕ)
abbrev Update := Frame × List ℚ × ℚ

abbrev ep := encPair encUnary encUnary
abbrev frameCode :=
  encPair (encPair (encPair (encList encUnary) encUnary) (encList Poly.Face.feasibilityInput))
    (encPair maskCode (encPair (encList ep) (encList (encPair encBool encUnary))))
abbrev updateCode := encPair frameCode (encPair (encList encRat) encRat)

def multiplier (i : Update) : ℚ :=
  (((i.2.2 :: i.2.1).map Rat.den).prod : ℚ) * ((i.1.1.1.1.length:ℚ) + 1)

def coefficient (i : Update) (p : Bool × ℕ) : ℤ :=
  if p.1 then (multiplier i * i.2.1.getD p.2 0).num else (p.2:ℤ)

def queryCosts (i : Update) := i.1.2.2.2.map (coefficient i)

def rebuild (i : Update) : Input :=
  let c := queryCosts i
  ((i.1.1.1,i.1.1.2.map (fun p => (p,c))),i.1.2.1,i.1.2.2.1.zip i.2.1,i.2.2)

def separate (i : Update) := select (rebuild i)

theorem multiplier_time : ComputableInPolyTime multiplier updateCode encRat := by
  unfold multiplier updateCode frameCode
  apply rat_mul'
  · apply rat_natCast.comp
    polytime
  apply rat_add' _ (const 1)
  apply rat_natCast.comp
  apply unary_to_binary.comp
  polytime

theorem queryCosts_time : ComputableInPolyTime queryCosts updateCode (encList encIntBin) := by
  unfold queryCosts
  refine mapWithInput (fst frameCode _).snd'.snd'.snd' ?_
  unfold coefficient
  apply ComputableInPolyTime.ite (snd _ _).fst'
  · apply rat_num.comp
    apply rat_mul' (multiplier_time.comp (fst _ _))
    exact listGetDWithInput (fst updateCode _).snd'.fst' (snd _ _).snd' 0
  unfold updateCode
  polytime

theorem rebuild_time : ComputableInPolyTime rebuild updateCode inputCode := by
  have ha : ComputableInPolyTime (fun i : Update => i.1.2.2.1.zip i.2.1)
      updateCode (encList arcCode) :=
    (zip ep encRat).comp ((fst _ _).snd'.snd'.fst'.prod (snd _ _).fst')
  have hc := queryCosts_time
  unfold rebuild inputCode setupCode Poly.Face.optimizationInput
  apply ComputableInPolyTime.prod
  · refine (fst _ _).fst'.fst'.prod (mapWithInput (fst _ _).fst'.snd' ?_)
    exact (snd _ _).prod (hc.comp (fst _ _))
  exact (fst _ _).snd'.fst'.prod (ha.prod (snd _ _).snd')

theorem separate_time : ComputableInPolyTime separate updateCode (encOption maskCode) :=
  select_time.comp rebuild_time

end Poly.Matching.Batch
