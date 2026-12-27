import Poly.LayoutHubs

/-! # Enumerating direct links and virtual stars, keeping physical pins as distinct keys -/
namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def eligible (A : Rows) (vs : List ℕ) (w : Wood) (x y : ℕ) :=
  (row A x).contains y &&
    if w.2.2.contains y then childOf w x != y && childOf w y != x
    else x != (centerAt A vs w y).1

def starEdge (A : Rows) (vs : List ℕ) (w : Wood) (x y : ℕ) : Link :=
  ((x,y),x,if w.2.2.contains y then y else (centerAt A vs w y).1)

def spokes (A : Rows) (vs : List ℕ) (w : Wood) (x : ℕ) :=
  (vs.filter (eligible A vs w x)).map (starEdge A vs w x)

def links (A : Rows) (vs : List ℕ) (w : Wood) : Table :=
  w.2.2.flatMap (spokes A vs w)

variable {α : Type} {e : α ↪ List Bool} {w : α → Wood}
    {x y : α → ℕ} {vs : α → List ℕ} {A : α → Rows}

@[fun_prop] theorem eligible_time (ha : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime vs e EL) (hw : ComputableInPolyTime w e EW)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => eligible (A t) (vs t) (w t) (x t) (y t)) e encBool := by
  unfold eligible
  fun_prop

@[fun_prop] theorem starEdge_time (ha : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime vs e EL) (hw : ComputableInPolyTime w e EW)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => starEdge (A t) (vs t) (w t) (x t) (y t)) e (encPair EP EP) := by
  unfold starEdge EP
  fun_prop

@[fun_prop] theorem spokes_time (ha : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime vs e EL) (hw : ComputableInPolyTime w e EW)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => spokes (A t) (vs t) (w t) (x t)) e ET := by
  unfold spokes ET
  fun_prop

@[fun_prop] theorem links_time (ha : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime vs e EL) (hw : ComputableInPolyTime w e EW) :
    ComputableInPolyTime (fun t => links (A t) (vs t) (w t)) e ET := by
  refine flatMapWithInput hw.snd'.snd' ?_
  exact spokes_time (ha.comp (fst _ _)) (hv.comp (fst _ _)) (hw.comp (fst _ _)) (snd _ _)

open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}

namespace Carved
variable (h : Carved I vs A G w T D) (H : (T.pieces D G site).Centers h.trunk.regrade)

def tip : H.Label → V
  | .inl d => d.val.2.val
  | .inr z => z.val.2.2

noncomputable def link (e : H.Label) : Link :=
  ((I (H.ends.a e).val,I (h.tip H e)),I (H.ends.a e).val,I (H.ends.b e).val)

include h in
theorem spoke (v : T.KeptV D) {z : Link} :
    z ∈ spokes A vs w (I v.val) ↔ ∃ y : V, eligible A vs w (I v.val) (I y) ∧
      starEdge A vs w (I v.val) (I y) = z := by
  simp only [spokes,List.mem_map,List.mem_filter,h.graph.names]
  constructor
  · rintro ⟨_,⟨⟨y,rfl⟩,he⟩,hz⟩
    exact ⟨y,he,hz⟩
  rintro ⟨y,he,hz⟩
  exact ⟨_,⟨⟨y,rfl⟩,he⟩,hz⟩

end Carved
end Poly.Layout
