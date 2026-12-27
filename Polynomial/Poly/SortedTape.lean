import Poly.SortedDictionary
import Poly.MarkRead

/-! # Feeding the ordered-piece procedure with the actual layout -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution} {r : C.Piece}

noncomputable def tape (h : Recorded d C) (hw : Written d C X w) :
    Mandate.Tape X.a X.b (graph (graphInput G,d) w.1) where
  idx := (encoding h hw).idx
  verts := congrArg List.range (order_eq h)
  ends := by
    intro e
    rw [(encoding h hw).ends]
    rcases sides X e with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
    · exact .inl rfl
    exact .inr rfl
  ne := fun e => (X.physical e).ne

theorem weak (X : Wiring C.packing G) (e : X.Wire) :
    X.level (X.b e) ≤ X.level (X.a e) := by
  cases e with
  | inl e =>
    change X.rank (part C.packing e.val.2) ≤ X.rank (part C.packing e.val.1)
    rw [(internal.mp e.property.1).2]
  | inr e => exact X.lower e

theorem fits (h : Recorded d C) (hw : Written d C X w) (ho : Downward X) (k : C.Piece) :
    Mandate.Fits X.a X.b (fiber k) X.level (row (fibers d) (name d C k)) (physicalRanks d w) := by
  obtain ⟨hv,he⟩ := cell h k
  refine ⟨?_,hv.1,ho k,weak X,ranks_eq h hw⟩
  intro j
  rw [← he]
  constructor
  · intro hj
    exact ⟨⟨j,hv.2 j hj⟩,mem_elems.mpr hj,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact mem_elems.mp hi

end Poly.Layout.Physical
