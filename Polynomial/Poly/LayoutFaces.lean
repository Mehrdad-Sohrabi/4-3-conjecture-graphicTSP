import Poly.LayoutTags
import Poly.LayoutBlock

/-! # Testing membership in the root-facing side of a cut vertex -/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def marked (p : Input) (o i : ℕ) :=
  plain p.2 i || (pieces p.2).any fun j =>
    (row (forest p.2) i).contains j &&
      (component (host p) (avoid (pieces p.2) i) o).contains j

def needed (p : Input) (o : ℕ) := (pieces p.2).filter (marked p o)

variable {α : Type} {e : α ↪ List Bool} {a : α → Record}

@[fun_prop] theorem forest' (ha : ComputableInPolyTime a e ERecord) :
    ComputableInPolyTime (fun t => forest (a t)) e ER := forest_time.comp ha

@[fun_prop] theorem host_for_faces {p : α → Input} (hp : ComputableInPolyTime p e EI) :
    ComputableInPolyTime (fun t => host (p t)) e ER := host_time.comp hp

theorem needed_time : ComputableInPolyTime (fun p : Input × ℕ => needed p.1 p.2)
    (encPair EI encUnary) EL := by
  unfold needed marked EL EI Block.Matrix.encInstance at *
  fun_prop

variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E}
    {I : V → ℕ} {vs : List ℕ} {A : Rows}

theorem Read.faces (h : Read I vs A (Separation.graph L)) {o i : V} (ho : o ≠ i) (y : V) :
    I y ∈ component A (avoid vs (I i)) (I o) ↔ Ear.Layer.faces L o i y := by
  constructor
  · intro hy c hc
    exact h.propagate (s:=avoid vs (I i)) List.filter_sublist.subset (fun v => c v ↔ c o)
      Iff.rfl (fun a ha b hb he ih =>
        (hc a b ((h.avoiding a i).mp (in_decode.mp ha)) ((h.avoiding b i).mp
          (in_decode.mp hb)) he).symm.trans ih) hy
  intro hf
  let S := avoid vs (I i)
  have hc (a b) (ha : a ≠ i) (hb : b ≠ i) (he : (Separation.graph L).Adj a b) :
      I a ∈ component A S (I o) ↔ I b ∈ component A S (I o) :=
    ⟨h.component_step ((h.avoiding _ _).mpr hb) he,
      h.component_step ((h.avoiding _ _).mpr ha) he.symm⟩
  exact (hf _ hc).mpr (comp_self ((h.avoiding _ _).mpr ho))

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

theorem marked_iff (h : Recorded d C) {o i : C.Piece} (ho : o ≠ i) :
    marked (graphInput G,d) (name d C o) (name d C i) ↔ Ear.Wiring.rooted C o i := by
  rw [marked,Bool.or_eq_true,plain_iff h,List.any_eq_true]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨v,hv,hv'⟩
    obtain ⟨j,rfl⟩ := (mem_pieces h).mp hv
    simp only [Bool.and_eq_true,List.contains_iff_mem] at hv'
    exact ⟨j,(forest_mem h _ _).mp hv'.1,((host_read h).faces ho j).mp hv'.2⟩
  rintro ⟨j,hj,hf⟩
  exact ⟨_,name_mem h j,(Bool.and_eq_true _ _).mpr ⟨List.contains_iff_mem.mpr
    ((forest_mem h _ _).mpr hj),List.contains_iff_mem.mpr (((host_read h).faces ho j).mpr hf)⟩⟩

theorem needed_iff (h : Recorded d C) {o i : C.Piece} (ho : o ≠ i) :
    name d C i ∈ needed (graphInput G,d) (name d C o) ↔ Ear.Wiring.rooted C o i := by
  rw [needed,List.mem_filter,marked_iff h ho,and_iff_right (name_mem h i)]

end Poly.Layout
