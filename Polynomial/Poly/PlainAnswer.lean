import Poly.PlainRead

namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}

/-- The two alternatives in the central single, or the exceptional double.
A rescue includes the original edge and a witness of its outside neighbour.
This is the precise input of Dispatch.hanging_spec. -/
def Receipt (C : Cover G) {K D : Finset C.Piece} {q : ↥D}
    {u : Edge C.packing G → Bool} (A : Course C.exterior K D u q) (r : Layout.Pair) :=
  let R := C.mixed q.val
  let i := R.port A.a.val
  let j := R.port A.b.val
  (r = (0,0) ∧ Twin A C.mixed) ∨
  (i ≠ j ∧ ((r = (0,0) ∧ (Circle.Close i j ∨ R.chord i j)) ∨
    ∃ e : Edge C.packing G, r = code e ∧ R.port e ≠ i ∧ R.port e ≠ j ∧
      ∃ w ∈ K, w ∉ D ∧ C.exterior.joins e q.val w))

def Answer (hint : Layout.Pair) (d : Record) (C : Cover G) (f : Frame) (out : Output) :=
  let K := partSet d C f.1
  let D := partSet d C f.2.1
  let side := Dispatch.divide hint d G C f.1
  (∃ q : ↥D, ∃ A : Course C.exterior K D side q,
    out.1 = name d C q.val + 2 ∧
    Runs (Dispatch.edgeCode hint d C f.1 f.2.1) A.net (out.2.1,out.2.2.1) ∧
    Receipt C A out.2.2.2) ∨
  (∃ q, ∃ B : Finset (Edge C.packing G),
    K = {q} ∧ D = K ∧ Three (C.mixed q) ∧ Spokes C.exterior q (C.mixed q) B ∧
    Within C.exterior K K B ∧ Solid C.exterior K K B ∧ RouteOut C.exterior K side B ∧
    out.1 = name d C q + 2 ∧ out.2.2.1 = [] ∧ out.2.2.2 = (0,0) ∧
    ∀ e, e ∈ B ↔ code e ∈ out.2.1.map Prod.fst)

theorem spare_joins {V E : Type} [DecidableEq V] {L : Links.Ends V E} {K D : Finset V}
    {q : ↥D} {R : Rim L q.val} {a b e : E} (hs : D ⊆ K) (h : Spare K D q R a b e) :
    ∃ w ∈ K, w ∉ D ∧ L.joins e q.val w := by
  have hq := q.property
  have hk := hs hq
  obtain ⟨hi,hn,_⟩ := h
  unfold live at hn
  rcases hi with hi|hi
  · exact ⟨L.b e,by grind,by grind,.inl ⟨hi,rfl⟩⟩
  exact ⟨L.a e,by grind,by grind,.inr ⟨rfl,hi⟩⟩

end Poly.Plain
