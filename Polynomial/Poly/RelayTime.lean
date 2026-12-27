import Poly.RelayGraph

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

section
variable {α : Type} {e : α ↪ List Bool} {p : α → Layout.Input}
    {D : α → Record} {W : α → Solution} {z : α → Layout.Pair} {i : α → ℕ}

@[fun_prop] theorem arrow_time (hd : ComputableInPolyTime D e ERecord)
    (hw : ComputableInPolyTime W e ESol) (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun u => arrow (D u) (W u) (z u)) e EP := by
  unfold arrow EP
  have hh := hw.snd'
  unfold EL at hh
  fun_prop

@[fun_prop] theorem selected_time (hp : ComputableInPolyTime p e EI)
    (hw : ComputableInPolyTime W e ESol) :
    ComputableInPolyTime (fun u => selected (p u) (W u)) e EE := by
  unfold selected EE EP
  have hh := exterior_time.comp hp
  have hx := hw.fst'
  unfold EE EP at hh hx
  simp only [Function.comp_def] at hh
  fun_prop

@[fun_prop] theorem quotient_time (hp : ComputableInPolyTime p e EI)
    (hw : ComputableInPolyTime W e ESol) :
    ComputableInPolyTime (fun u => quotient (p u) (W u)) e ER := by
  unfold quotient
  apply rows_time
  · exact order' hp.snd'
  unfold ET
  fun_prop

@[fun_prop] theorem crosses_time (hp : ComputableInPolyTime p e EI)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun u => crosses (p u) (W u) (i u)) e encBool := by
  unfold crosses
  fun_prop
end

end Poly.Layout.Physical.Remote
