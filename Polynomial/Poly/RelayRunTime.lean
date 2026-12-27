import Poly.RelayPanel

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}
theorem pick_time {α : Type} {e : α ↪ List Bool}
    {J : α → Job} {W : α → Solution} {V : α → ℕ} {Z : α → Wide.Law}
    (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hv : ComputableInPolyTime V e encUnary) (hl : ComputableInPolyTime Z e Wide.ELaw) :
    ComputableInPolyTime (fun x => pick (J x) (W x) (V x) (Z x)) e EL := by
  have ht := Loans.choices_time.comp ((((hj.fst'.prod hv).prod hw).prod hl).prod hj.snd')
  have hh := exclude (listAppend' (terminals_time.comp (hj.prod hw)) ht)
    (targets_time.comp (hj.prod hw))
  simp only [Function.comp_def] at hh
  exact hh
where
  exclude {α : Type} {e : α ↪ List Bool} {b t : α → List ℕ}
      (hb : ComputableInPolyTime b e EL) (ht : ComputableInPolyTime t e EL) :
      ComputableInPolyTime (fun x => (b x).filter fun i => !(t x).contains i) e EL := by
    unfold EL at *
    fun_prop


theorem task_time (hg : ComputableInPolyTime g EWJob ER) :
    ComputableInPolyTime (task g) EJob Wide.ETask := by
  have hj : ComputableInPolyTime (fun j : Job => j) EJob EJob := id'
  have hw := layout_time.comp named_time
  have ha := named_time.prod hw
  have hl := distribution_time named_time hw (hg.comp ha)
  have ht := pick_time named_time hw hj.snd' hl
  exact (((hj.prod hw).prod hl).prod (flip_time.comp ha)).prod ht

theorem tests_time (hf : ComputableInPolyTime f EDesk Weave.ES)
    (hg : ComputableInPolyTime g EWJob ER) :
    ComputableInPolyTime (tests f g) EI encMasks := by
  have hh := (Wide.run_time (ArcHost.augment_time hf)).comp (task_time hg)
  simp only [Function.comp_def] at hh
  have hb : ComputableInPolyTime (pass f g) EJob encMasks := hh
  refine flatMapWithInput (f:=fun p : Layout.Input => fun i => pass f g (p,i))
    (list:=fun p : Layout.Input => List.range (order p.2)) ?_
    hb
  fun_prop

end Poly.Layout.Physical.Remote
