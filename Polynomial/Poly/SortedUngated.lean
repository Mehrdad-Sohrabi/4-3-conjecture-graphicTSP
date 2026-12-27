import Poly.SortedCases

/-! # Direct branch when reserving one exit at each nonroot member suffices -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {f : Book} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution} {r : C.Piece} {v : Fin n}


def empty : Book := fun _ => []

theorem empty_time : ComputableInPolyTime empty EBookInput Outer.encTable := const []

def ReserveBudget (X : Wiring C.packing G) (v : Fin n) :=
  Service X v (fun _ => ∅)

theorem ungated (h : Trim.Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hc : Circles C) (v : Fin n)
    (hsize : ∀ X : Wiring C.packing G,
      Written d C X (layout (job d C (C.owner v))) → ReserveBudget X v) :
    Bounds C (candidates empty (graphInput G,d)) := by
  obtain ⟨X,hw,hr,ho,_⟩ := layout_correct h hg hn (C.owner v)
  exact direct (r:=C.owner v) (v:=v) (f:=empty) h hw rfl hc rfl hr ho
    (P:=fun _ => ∅) ⟨by simp [empty]⟩ (by simp [Bundle]) (hsize X hw)

end Poly.Layout.Physical
