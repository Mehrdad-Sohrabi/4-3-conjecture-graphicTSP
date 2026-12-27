import Poly.LayoutEngine

/-! # Choosing the attachment for a later ear

The extra input is a physical edge. If it is absent from the boundary,
the first boundary label serves. Any hint therefore gives a legal two-sided
request, including on arbitrary intermediate inputs satisfying the cover
hypotheses. An override may refer to any one contact on the requested port.
-/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def anchor (hint : Pair) (p : Input) (s : List ℕ) :=
  let bs := boundary p s
  if bs.contains hint then hint else bs.headD (0,0)

def side (hint : Pair) (p : Input) (s : List ℕ) (z : Pair) :=
  key p.2 s z == key p.2 s (anchor hint p s)

variable {α : Type} {e : α ↪ List Bool}
    {b : α → List ℕ} {p : α → Input} {z w : α → Pair}

@[fun_prop] theorem anchor_time (hw : ComputableInPolyTime w e EP)
    (hp : ComputableInPolyTime p e EI) (hb : ComputableInPolyTime b e EL) :
    ComputableInPolyTime (fun t => anchor (w t) (p t) (b t)) e EP := by
  have ha := boundary_time hp hb
  exact ComputableInPolyTime.ite (ComputableInPolyTime.contains ha hw) hw
    (listHeadDWithInput ha (const (0,0)))

@[fun_prop] theorem side_time (hw : ComputableInPolyTime w e EP)
    (hp : ComputableInPolyTime p e EI) (hb : ComputableInPolyTime b e EL)
    (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun t => side (w t) (p t) (b t) (z t)) e encBool := by
  unfold side
  fun_prop

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s : List ℕ} {i j : C.Piece} {u v : Edge C.packing G}

noncomputable def divide (hint : Pair) (d : Record) (G : SimpleGraph (Fin n))
    (C : Cover G) (s : List ℕ) (u : Edge C.packing G) :=
  side hint (graphInput G,d) s (code u)

theorem respects (hint : Pair) (h : Recorded d C)
    (ha : Ear.Attached C.exterior j (decode (name d C) s)) :
    Ear.Layer.Respects C.mixed (decode (name d C) s) j (divide hint d G C s) := by
  intro e he z hz hp
  unfold divide side
  rw [(key_iff h ha he hz).mpr hp]

theorem reserve (h : Recorded d C)
    (ha : Ear.Attached C.exterior j (decode (name d C) s))
    (hu : Ear.boundary C.exterior (decode (name d C) s) u)
    (hv : Ear.boundary C.exterior (decode (name d C) s) v) :
    divide (code v) d G C s u = true ↔ (C.mixed j).port u = (C.mixed j).port v := by
  have hm := List.contains_iff_mem.mpr ((boundary_mem h s v).mpr hv)
  simp only [divide,side,anchor,hm,ite_true,beq_iff_eq,key_iff h ha hu hv]

theorem proper (hint : Pair) (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n))
    (hu : ∃ u, Ear.boundary C.exterior (decode (name d C) s) u) :
    Ear.Request C.exterior (decode (name d C) s) (divide hint d G C s) := by
  obtain ⟨u,hu⟩ := hu
  have he : anchor hint (graphInput G,d) s ∈ boundary (graphInput G,d) s := by
    unfold anchor
    dsimp only
    split
    · exact List.contains_iff_mem.mp (by assumption)
    exact head_witness (0,0) ⟨code u,(boundary_mem h s u).mpr hu⟩
  obtain ⟨e,heq⟩ := (in_exterior h).mp (List.mem_filter.mp he).1
  have he' := (boundary_mem h s e).mp (heq.symm ▸ he)
  obtain ⟨z,hz,hne⟩ := key_nonconstant h hg hn he'
  rintro (_|_)
  · exact ⟨z,hz,by rw [divide,side,← heq];simp [hne]⟩
  exact ⟨e,he',by rw [divide,side,← heq];simp⟩

end Poly.Layout.Dispatch
