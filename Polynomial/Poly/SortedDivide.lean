import Poly.SortedSwitch
import Poly.SortedPooled
import Poly.SortedSafe

/-! # Simultaneous registration on an arbitrary subset of members -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {U : List ℕ} {A B : Rows} {P Q : Fin n → Finset X.Wire}

def splitReq (d : Record) (U : List ℕ) (P Q : Fin n → Finset X.Wire) (v : Fin n) :=
  if leader d v.val ∈ U then P v else Q v

theorem divide (h : Recorded d C) (hw : Written d C X w)
    (ha : Outer.Requests (encoding h hw) A P)
    (hb : Outer.Requests (encoding h hw) B Q) (U : List ℕ) :
    Outer.Requests (encoding h hw) (distribute d U A B) (splitReq d U P Q) := by
  constructor
  intro v j
  change j ∈ row (distribute d U A B) v.val ↔ _
  simp only [distribute,order_eq h,row_range,splitReq,List.contains_iff_mem]
  split
  · exact ha.mem v j
  exact hb.mem v j

theorem split_at (h : Recorded d C) {k : C.Piece} {v : Fin n} (hv : v ∈ fiber k) :
    splitReq d U P Q v = if name d C k ∈ U then P v else Q v := by
  rw [splitReq,←name_owner h,show C.owner v = k from mem_fiber.mp hv]

def Records (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece)
    (P : Fin n → Finset X.Wire) :=
  Mandate.Emits (tape h hw) (fiber k) (row (fibers d) (name d C k))
        (physicalRanks d w) (decide (k = r)) P

theorem allocated (h : Recorded d C) (hw : Written d C X w) (r : C.Piece) (U : List ℕ) :
    ∃ P, Outer.Requests (encoding h hw)
        (distribute d U (gates ((graphInput G,d),w)) (tickets (graphInput G,d) w (name d C r))) P ∧
      (∀ k, name d C k ∈ U → ∀ v ∈ fiber k, Mandate.Best X.a X.b v (exitsAt X v) (P v)) ∧
      (∀ k, name d C k ∉ U → Records h hw r k P) := by
  obtain ⟨P,hp,_,hs⟩ := gates_spec h hw
  obtain ⟨Q,hq,ht⟩ := ticket_spec h hw r
  refine ⟨_,divide h hw hp hq U,?_,?_⟩
  · intro k hk v hv
    rw [split_at h hv,ite_eq_left hk]
    exact hs v
  intro k hk v hv
  rw [split_at h hv,ite_eq_right hk]
  exact ht k v hv

end Poly.Layout.Physical
