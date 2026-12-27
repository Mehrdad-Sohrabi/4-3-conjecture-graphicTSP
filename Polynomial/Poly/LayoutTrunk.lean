import Poly.LayoutSeed

/-! # Correctness of the computed pruned trunk at a marked stage -/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {r o x : C.Piece} {f : Frame}

theorem mark_idx (h : Recorded d C) (hf : Framed d C o x s f) (i : Points d C f.2.1) :
    point d C f.2.1 i ∈ marks f ↔ Ear.Layer.need (Ear.Wiring.rooted C o) i := by
  rcases i with (_|_|i)
  · simp [marks,point,Ear.Layer.need,Ear.Layer.node]
  · simp [marks,point,Ear.Layer.need,Ear.Layer.node]
  simp only [marks,point,List.mem_map,List.mem_filter,List.contains_iff_mem,Nat.add_right_cancel_iff,
    Ear.Layer.need,Ear.Layer.node,Option.some.injEq]
  constructor
  · rintro ⟨_,⟨_,hm⟩,rfl⟩
    exact ⟨i,rfl,(hf.marks i.val i.property).mp hm⟩
  rintro ⟨j,rfl,hh⟩
  exact ⟨_,⟨in_decode.mp i.property,(hf.marks _ i.property).mpr hh⟩,rfl⟩

theorem pick_mark (h : Recorded d C) (hf : Framed d C o x s f) (ht : f.2.1 ⊆ pieces d)
    (hm : (marks f).isEmpty = false) :
    ∃ z : ↥(partSet d C f.2.1), Ear.Wiring.rooted C o z.val ∧
      (marks f).headD 0 = point d C f.2.1 (Ear.Layer.node z) := by
  have hh := head_witness 0 ((populated (marks f)).mp (by rw [hm];rfl))
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hh
  obtain ⟨hi,hv⟩ := List.mem_filter.mp hi
  obtain ⟨v,rfl⟩ := (mem_pieces h).mp (ht hi)
  exact ⟨⟨v,in_decode.mpr hi⟩,(hf.marks _ (in_decode.mpr hi)).mp (List.contains_iff_mem.mp hv),he.symm⟩

theorem fits (h : Recorded d C) (hf : Framed d C o x s f) (ht : f.2.1 ⊆ pieces d)
    (hr : r ∉ partSet d C f.2.1) :
    Growth.Fits (point d C f.2.1) (Separation.graph (split d C f.1 f.2.1))
      (rails d C f.1 f.2.1 r) (Ear.Layer.leftRoot _)
      (source (graphInput G,d) f (name d C r)) := by
  have hforest : Forest.Acyclic (V:=C.Piece) (prescribed C.packing) := by
    convert Contraction.forest C.packing using 1
  exact ⟨hf.rows,rod_read h ht hf.rows _,rfl,fun _ _ he => he.1,
    hf.linked.connected,Ear.Layer.acyclic hforest hr _ _⟩

abbrev PlanFor (d : Record) (C : Cover G) (o r : C.Piece) (f : Frame) :=
  Ear.Layer.Plan C.exterior (partSet d C f.1) (partSet d C f.2.1)
    (sides d G C f.1) (Ear.Wiring.rooted C o) (prescribed C.packing) r

structure Prepared (d : Record) (C : Cover G) (o x : C.Piece) (s : List ℕ) (q : Result) : Prop where
  spec : Framed d C o x s q.1
  mandatory : ∀ i : Points d C q.1.2.1, point d C q.1.2.1 i ∈ marks q.1 ↔
    Ear.Layer.need (Ear.Wiring.rooted C o) i
  rooted : ∃ r, q.2.1 = name d C r ∧
    Ear.SingleRoot (prescribed C.packing) (partSet d C q.1.1) r ∧
    (Ear.Layer.Cross (prescribed C.packing) (partSet d C q.1.1) →
      Ear.SingleRoot (Separation.graph C.exterior) (partSet d C q.1.1) r) ∧
    ((marks q.1).isEmpty = false → ∃ P : PlanFor d C o r q.1,
      Ear.Layer.Loaded C.rail P ∧ TreeRead (point d C q.1.2.1) q.2.2.1 P.B ∧
        TreeRead (fun i => point d C q.1.2.1 i.val) q.2.2.2 P.T)

theorem prepare (h : Recorded d C) (hf : Framed d C o x s f)
    (hk : f.1 ⊆ pieces d) (ht : f.2.1 ⊆ pieces d)
    (hl : f.2.2.2.2.2.1.length = order d + 2)
    (ho : name d C o ∉ s)
    (hp : Ear.Prior C.exterior (partSet d C s) univ)
    (hr : Ear.Layer.Parents C.exterior (prescribed C.packing) (partSet d C s)) :
    let a := seed d f.1 (name d C o)
    let w := orient (graphInput G,d) f a
    Prepared d C o x s (f,a,w,pruning w (marks f)) := by
  have ho' : o ∉ partSet d C s := mt in_decode.mp ho
  have ha : name d C o ∉ f.1 := fun hh =>
    ho' (hf.privateSet.sub_compl (in_decode.mpr hh))
  obtain ⟨r,he,hr',hc⟩ := seed_spec h hk ha (hr _ hf.privateSet)
  refine ⟨hf,mark_idx h hf,r,he,hr',hc,?_⟩
  change (marks f).isEmpty = false → _
  intro hm
  obtain ⟨z,hz,he'⟩ := pick_mark h hf ht hm
  obtain ⟨g,hg,_⟩ := hf.center
  have hsub : prescribed C.packing ≤ Separation.graph C.exterior :=
    fun _ _ he => Ear.host_adj (graph_mono C.packing_host he)
  have hA (i : C.Piece) (hi : i ∈ partSet d C f.2.1) (j) (hj : j ∈ partSet d C f.2.1)
      (hij : (prescribed C.packing).Adj i j) : Ear.Wiring.rooted C o i :=
    .inr ⟨j,hij,Ear.Layer.faces_out hf.privateSet hg hp ho' ⟨i,hi⟩ j (hsub hij) (.inl hj)⟩
  have fit := fits h hf ht (r:=r) (fun hh => hr'.1 (hg.sub hh))
  obtain ⟨P,hP,hread⟩ := load C.rail hg hr' hsub hA z hz fit
    (fun i => (point_lt h ht i).trans_eq hl.symm)
  have ht' : TreeRead (point d C f.2.1) (orient (graphInput G,d) f (seed d f.1 (name d C o))) P.B := by
    rw [he,orient,he']
    exact hread
  exact ⟨P,hP,ht',ht'.prunes (mark_idx h hf)⟩

theorem run_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hs : s ⊆ pieces d)
    (hx : name d C x ∈ s) (ho : name d C o ∉ s)
    (hp : Ear.Prior C.exterior (partSet d C s) univ)
    (hr : Ear.Layer.Parents C.exterior (prescribed C.packing) (partSet d C s)) :
    Prepared d C o x s (run ((graphInput G,d),name d C o,name d C x,s)) := by
  let p : State := ((graphInput G,d),name d C o,name d C x,s)
  have hk : parcel p ⊆ pieces d := List.Subset.trans component_sub hs
  have ht : center p ⊆ pieces d := List.Subset.trans List.filter_sublist.subset hk
  exact prepare h (stage_spec h hg hn hs hx ho) hk ht
    (show (rows (order d + 2) _).length = _ by simp [rows]) ho hp hr

end Poly.Layout
