import Poly.TrimLocalTime
import Poly.TrimTicket
import Poly.PruneLocalTime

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

theorem test_time : TrimTime canTrim := by
  let z := fst EWJob (encPair encUnary EL)
  let y := snd EWJob (encPair encUnary EL)
  exact canTrim_time z.fst' z.snd' y.fst' y.snd'

def selection (j : Job) (w : Solution) (i : ℕ) :=
  localDrop j w i ((pruneOptions canTrim j w i).headD (0,0,0))

def computed (j : Job) (w : Solution) :=
  (List.range (order j.1.2)).map fun x =>
    row (localTickets j w (selection j w (leader j.1.2 x))) x

def merged (j : Job) (w : Solution) (T : Rows) :=
  distribute j.1.2 (pruneNames canTrim j w) (computed j w) T

variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution}
    {I : α → ℕ} {R : α → Rows}

theorem selection_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun x => selection (J x) (W x) (I x)) e EL :=
  localDrop_time hj hw hi (headD' (0,0,0) (pruneOptions_time test_time hj hw hi))

theorem merged_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (ht : ComputableInPolyTime R e ER) :
    ComputableInPolyTime (fun x => merged (J x) (W x) (R x)) e ER := by
  let z := fst e encUnary
  let y := snd e encUnary
  have hd := hj.fst'.snd'
  have hi := leader_time (hd.comp z) y
  have hs := selection_time (hj.comp z) (hw.comp z) hi
  have h₂ := localTickets_time (hj.comp z) (hw.comp z) hs
  have hu : ComputableInPolyTime (fun x => List.range (order (J x).1.2)) e EL := by
    have hm := order_time.comp hd
    unfold EL
    fun_prop
  apply distribute_time hd ((pruneNames_time test_time).comp (hj.prod hw)) _ ht
  exact mapWithInput (f:=fun x v =>
    row (localTickets (J x) (W x) (selection (J x) (W x) (leader (J x).1.2 v))) v)
      hu (row_time h₂ y)

theorem canTrim_iff (h : Recorded d C) {A : List ℕ} :
    canTrim (job d C r) w (name d C k) A = true ↔ ScopePass d C w r k A := by
  have he : (name d C k == name d C r) = decide (k = r) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,(name_inj h).eq_iff]
  simp only [canTrim,quote,job,he,allowance_eq h]
  exact trim_cost h _

end Poly.Layout.Physical.Remote
