import Poly.WeaveSweep
import Poly.WeaveTables
import Poly.WeaveExit

/-! # A deterministic member sweep, including the terminal machines

The third and second terminal routines propose internal multiplicities.
For each exterior row add the selected exits of the member. Two copies
of one prescribed reserve are needed only away from the root when there
is no selected exit. Offers in addition to the computed terminal tables
are allowed, for example multiplicities from a small exceptional graph.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}

def outgoing (p : Common) (s : List ℕ) :=
  p.2.2.filter fun e => s.contains e.1 && !s.contains e.2

def pay (p : Common) (u : Station) :=
  let d := outgoing p u.1.1.verts
  if d.isEmpty && !u.1.1.verts.contains p.1 then [u.2.1,u.2.1] else d

def offer (n : ℕ) (p : Common) (u : Station) : Offer :=
  (u.1.1.verts,(tables u).map fun x => extend n u.1.1 x (pay p u))

abbrev Book := ℕ × List Station
abbrev EBook := encPair encUnary (encList ES)

def evaluate : Evaluate Book := fun x => x.1.2.map (offer x.1.1 x.2.1)

theorem pay_time : ComputableInPolyTime (fun x : Common × Station => pay x.1 x.2)
    (encPair ECommon ES) EBorder := by
  have hf : ComputableInPolyTime (fun x : Common × Station => outgoing x.1 x.2.1.1.verts)
      (encPair ECommon ES) EBorder := by
    unfold outgoing ECommon ES Suppress.encTriple EBorder ER EL
    polytime
  have hi := (listIsEmpty' _).comp hf
  have hz : ComputableInPolyTime (fun x : Common × Station => !(x.2.1.1.verts.contains x.1.1))
      (encPair ECommon ES) encBool := by
    unfold ECommon ES Suppress.encTriple EBorder ER EL
    polytime
  have ha := (snd ECommon ES).snd'.fst'
  exact ComputableInPolyTime.ite (bool_and' hi hz)
    (cons' ha (cons' ha (const []))) hf

theorem offer_time : ComputableInPolyTime
    (fun x : (ℕ × Common) × Station => offer x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary ECommon) ES) EOffer := by
  let z := encPair encUnary ECommon
  have n := (fst z ES).fst'
  have p := (fst z ES).snd'
  have s := snd z ES
  have hx := s.fst'.fst'
  have he := pay_time.comp (p.prod s)
  have hv : ComputableInPolyTime (fun x : (ℕ × Common) × Station => x.2.1.1.verts)
      (encPair z ES) EL := by unfold z ES Suppress.encTriple EL; polytime
  have ha := fst (encPair z ES) EL
  have ht := extend_time.comp (((n.comp ha).prod ((hx.comp ha).prod (snd _ _))).prod (he.comp ha))
  have hl := mapWithInput (f:=fun y : (ℕ × Common) × Station => fun x =>
    extend y.1.1 y.2.1.1 x (pay y.1.2 y.2)) (tables_time.comp s) ht
  exact hv.prod hl

theorem evaluate_time : Efficient EBook evaluate := by
  let z := encPair EBook (encPair ECommon Program.EB)
  have a := fst EBook (encPair ECommon Program.EB)
  have b := snd EBook (encPair ECommon Program.EB)
  have y := fst z ES
  have ht := offer_time.comp (((a.fst'.prod b.fst').comp y).prod (snd z ES))
  exact mapWithInput (f:=fun x : Book × Common × List Bool => offer x.1.1 x.2.1) a.snd' ht

theorem automatic_machine : RunsInPolyTime (EPayload EBook) (encList ERow) (sweep evaluate) :=
  runsInPolyTime_of_computableInPolyTime (sweep_time evaluate_time)

end Poly.Weave
