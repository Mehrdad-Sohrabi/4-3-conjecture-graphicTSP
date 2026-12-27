import Poly.RelayTime
import Poly.RelayTest

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution} {I : α → ℕ}

@[fun_prop] theorem quiet_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun u => quiet (J u) (W u) (I u)) e encBool := by
  have hd := hj.fst'.snd'
  have hm := graph_time.comp (hj.fst'.prod hw.fst')
  have hy : ComputableInPolyTime (fun u => dropTable (J u) (W u)) e ER :=
    ramps_time hm (ranks_time hd hw)
  simp only [Function.comp_def] at hm
  unfold quiet
  fun_prop

theorem targets_time :
    ComputableInPolyTime (fun a : Job × Solution => targets a.1 a.2) EWJob EL := by
  have hj := fst EJob ESol
  have hw := snd EJob ESol
  have hd := hj.fst'.snd'
  have hm := graph_time.comp (hj.fst'.prod hw.fst')
  have hy : ComputableInPolyTime (fun a : Job × Solution => dropTable a.1 a.2) EWJob ER :=
    ramps_time hm (ranks_time hd hw)
  exact choose_list hj hw hy (roundMembers_time.comp hd) terminals_time
where
  choose_list {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution} {R : α → Rows} {U B : α → List ℕ}
      (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
      (hr : ComputableInPolyTime R e ER) (hu : ComputableInPolyTime U e EL)
      (hb : ComputableInPolyTime B e EL) :
      ComputableInPolyTime (fun x => (B x).filter fun i => (U x).contains i &&
        howMany (R x) (row (fibers (J x).1.2) i) == 2 &&
          crosses (J x).1 (W x) i && quiet (J x) (W x) i) e EL := by
    unfold EL at *
    fun_prop

end Poly.Layout.Physical.Remote
