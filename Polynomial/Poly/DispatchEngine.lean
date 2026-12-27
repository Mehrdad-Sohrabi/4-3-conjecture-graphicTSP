import Poly.DispatchRods

/-! # Computing the entire split and pruned trunk with an arbitrary hint -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def stage (hint : Pair) (p : State) : Frame :=
  let r := network hint p.1 (parcel p) (center p)
  (parcel p,center p,mapTo p,nodes (center p),r,rows (order p.1.2 + 2) r,needed p.1 p.2.1)

def run (hint : Pair) (p : State) : Result :=
  let f := stage hint p
  let r := seed p.1.2 f.1 p.2.1
  let w := orient hint p.1 f r
  (f,r,w,pruning w (marks f))

def engine (hint : Pair) (p : State) := enrich (run hint p)


abbrev InputS := Pair × State
abbrev EIS := encPair EP ES

theorem stage_time : ComputableInPolyTime (fun p : InputS => stage p.1 p.2) EIS EF := by
  have ha := snd EP ES
  have hv := (snd EP ES).fst'
  have h := network_time (fst EP ES) hv (parcel_time.comp ha) (center_time.comp ha)
  have hn : ComputableInPolyTime (fun p : State => order p.1.2 + 2) ES encUnary := by
    unfold ES EI Block.Matrix.encInstance
    fun_prop
  have ht : ComputableInPolyTime (fun p : State => needed p.1 p.2.1) ES EL :=
    needed_time.comp (g:=fun p : State => (p.1,p.2.1)) ((fst _ _).prod (snd _ _).fst')
  exact (parcel_time.comp ha).prod ((center_time.comp ha).prod ((mapTo_time.comp ha).prod
    ((nodes_time (center_time.comp ha)).prod (h.prod ((rows_time (hn.comp ha) h).prod (ht.comp ha))))))

theorem run_time : ComputableInPolyTime (fun p : InputS => run p.1 p.2) EIS EX := by
  have h := (snd EP ES).fst'
  have hr := seed_time h.snd' stage_time.fst' (snd EP ES).snd'.fst'
  have hw := orient_time (fst EP ES) h stage_time hr
  exact stage_time.prod (hr.prod (hw.prod (pruning_time hw (marks_time stage_time))))

theorem engine_time : ComputableInPolyTime (fun p : InputS => engine p.1 p.2) EIS EOut :=
  enrich_time.comp run_time

theorem machine : RunsInPolyTime EIS EOut (fun p : InputS => engine p.1 p.2) :=
  runsInPolyTime_of_computableInPolyTime engine_time

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t vs : List ℕ} {o r i j x : C.Piece} {f : Frame} {q : Result} {z : Pair} {A : Rows}

structure Framed (hint : Pair) (d : Record) (C : Cover G) (o x : C.Piece) (s : List ℕ)
    (f : Frame) : Prop where
  starts : name d C x ∈ f.1
  privateSet : Ear.Private (Separation.graph C.exterior) (partSet d C s)ᶜ (partSet d C f.1)
  center : ∃ g, Ear.Block C.exterior (partSet d C f.1) (partSet d C f.2.1) g ∧
    ∀ v ∈ partSet d C f.1, (name d C v,name d C (g v)) ∈ f.2.2.1
  proper : Ear.Request C.exterior (partSet d C f.1) (divide hint d G C f.1)
  respects : ∀ j, Ear.Attached C.exterior j (partSet d C f.1) →
    Ear.Layer.Respects C.mixed (partSet d C f.1) j (divide hint d G C f.1)
  active : f.2.2.2.2.1 = network hint (graphInput G,d) f.1 f.2.1
  rows : Read (point d C f.2.1) f.2.2.2.1 f.2.2.2.2.2.1
    (Separation.graph (split hint d C f.1 f.2.1))
  linked : Separation.Nonseparable (split hint d C f.1 f.2.1)
  intact : Labelled.noBridge (split hint d C f.1 f.2.1).a (split hint d C f.1 f.2.1).b
  marks : ∀ i ∈ partSet d C f.2.1, name d C i ∈ f.2.2.2.2.2.2 ↔ Ear.Wiring.rooted C o i

theorem stage_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hs : s ⊆ pieces d)
    (hx : name d C x ∈ s) (ho : name d C o ∉ s) :
    Framed hint d C o x s (stage hint ((graphInput G,d),name d C o,name d C x,s)) := by
  let p : State := ((graphInput G,d),name d C o,name d C x,s)
  have h₁ : parcel p ⊆ s := component_sub
  have h₂ : parcel p ⊆ pieces d := List.Subset.trans h₁ hs
  have h₃ : center p ⊆ parcel p := List.filter_sublist.subset
  have hp : Ear.Private (Separation.graph C.exterior) (partSet d C s)ᶜ (partSet d C (parcel p)) :=
    (host_read h).private_component hs hx
  have hstart : name d C x ∈ parcel p := comp_self hx
  have he := root_edge h hg hn hstart (fun hh => ho (h₁ hh))
  obtain ⟨g,hg',hmap⟩ := (host_read h).central_spec h₂ hp.conn he
  have hr : Ear.Request C.exterior (partSet d C (parcel p)) (divide hint d G C (parcel p)) := by
    obtain ⟨i,hi,j,hj,_,z,hz⟩ := he
    exact proper hint h hg hn ⟨z,i,hi,j,hj,hz⟩
  have hh := Separation.split_preserves (hg'.nonseparable hp.conn Contraction.loopless hr)
    (hg'.proper hr)
  refine ⟨hstart,hp,⟨g,hg',?_⟩,hr,fun _ ht => respects hint h ht,rfl,
    split_read (hint:=hint) h (List.Subset.trans h₃ h₂) (parcel p),hh.1,hh.2,?_⟩
  · intro v hv
    exact List.mem_map.mpr ⟨_,in_decode.mp hv,Prod.ext rfl (hmap v hv)⟩
  intro v hv
  exact needed_iff h (fun he => ho (he.symm ▸ h₁ (h₃ (in_decode.mp hv))))

theorem mark_idx (h : Recorded d C) (hf : Framed hint d C o x s f) (i : Points d C f.2.1) :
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

theorem pick_mark (h : Recorded d C) (hf : Framed hint d C o x s f) (ht : f.2.1 ⊆ pieces d)
    (hm : (marks f).isEmpty = false) :
    ∃ z : ↥(partSet d C f.2.1), Ear.Wiring.rooted C o z.val ∧
      (marks f).headD 0 = point d C f.2.1 (Ear.Layer.node z) := by
  have hh := head_witness 0 ((populated (marks f)).mp (by rw [hm];rfl))
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hh
  obtain ⟨hi,hv⟩ := List.mem_filter.mp hi
  obtain ⟨v,rfl⟩ := (mem_pieces h).mp (ht hi)
  exact ⟨⟨v,in_decode.mpr hi⟩,(hf.marks _ (in_decode.mpr hi)).mp (List.contains_iff_mem.mp hv),he.symm⟩

theorem fits (h : Recorded d C) (hf : Framed hint d C o x s f) (ht : f.2.1 ⊆ pieces d)
    (hr : r ∉ partSet d C f.2.1) :
    Growth.Fits (point d C f.2.1) (Separation.graph (split hint d C f.1 f.2.1))
      (rails hint d C f.1 f.2.1 r) (Ear.Layer.leftRoot _)
      (source hint (graphInput G,d) f (name d C r)) := by
  have hforest : Forest.Acyclic (V:=C.Piece) (prescribed C.packing) := by
    convert Contraction.forest C.packing using 1
  exact ⟨hf.rows,rod_read (hint:=hint) h ht hf.rows _,rfl,fun _ _ he => he.1,
    hf.linked.connected,Ear.Layer.acyclic hforest hr _ _⟩

abbrev PlanFor (hint : Pair) (d : Record) (C : Cover G) (o r : C.Piece) (f : Frame) :=
  Ear.Layer.Plan C.exterior (partSet d C f.1) (partSet d C f.2.1)
    (divide hint d G C f.1) (Ear.Wiring.rooted C o) (prescribed C.packing) r

structure Prepared (hint : Pair) (d : Record) (C : Cover G) (o x : C.Piece) (s : List ℕ) (q : Result) : Prop where
  spec : Framed hint d C o x s q.1
  mandatory : ∀ i : Points d C q.1.2.1, point d C q.1.2.1 i ∈ marks q.1 ↔
    Ear.Layer.need (Ear.Wiring.rooted C o) i
  rooted : ∃ r, q.2.1 = name d C r ∧
    Ear.SingleRoot (prescribed C.packing) (partSet d C q.1.1) r ∧
    (Ear.Layer.Cross (prescribed C.packing) (partSet d C q.1.1) →
      Ear.SingleRoot (Separation.graph C.exterior) (partSet d C q.1.1) r) ∧
    ((marks q.1).isEmpty = false → ∃ P : PlanFor hint d C o r q.1,
      Ear.Layer.Loaded C.rail P ∧ TreeRead (point d C q.1.2.1) q.2.2.1 P.B ∧
        TreeRead (fun i => point d C q.1.2.1 i.val) q.2.2.2 P.T)

theorem prepare (h : Recorded d C) (hf : Framed hint d C o x s f)
    (hk : f.1 ⊆ pieces d) (ht : f.2.1 ⊆ pieces d)
    (hl : f.2.2.2.2.2.1.length = order d + 2)
    (ho : name d C o ∉ s)
    (hp : Ear.Prior C.exterior (partSet d C s) univ)
    (hr : Ear.Layer.Parents C.exterior (prescribed C.packing) (partSet d C s)) :
    let a := seed d f.1 (name d C o)
    let w := orient hint (graphInput G,d) f a
    Prepared hint d C o x s (f,a,w,pruning w (marks f)) := by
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
  have ht' : TreeRead (point d C f.2.1) (orient hint (graphInput G,d) f (seed d f.1 (name d C o))) P.B := by
    rw [he,orient,he']
    exact hread
  exact ⟨P,hP,ht',ht'.prunes (mark_idx h hf)⟩

theorem run_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hs : s ⊆ pieces d)
    (hx : name d C x ∈ s) (ho : name d C o ∉ s)
    (hp : Ear.Prior C.exterior (partSet d C s) univ)
    (hr : Ear.Layer.Parents C.exterior (prescribed C.packing) (partSet d C s)) :
    Prepared hint d C o x s (run hint ((graphInput G,d),name d C o,name d C x,s)) := by
  let p : State := ((graphInput G,d),name d C o,name d C x,s)
  have hk : parcel p ⊆ pieces d := List.Subset.trans component_sub hs
  have ht : center p ⊆ pieces d := List.Subset.trans List.filter_sublist.subset hk
  exact prepare h (stage_spec (hint:=hint) h hg hn hs hx ho) hk ht
    (show (rows (order d + 2) _).length = _ by simp [rows]) ho hp hr

structure Ready (hint : Pair) (d : Record) (C : Cover G) (o x : C.Piece) (s : List ℕ) (out : Output) : Prop where
  prepared : Prepared hint d C o x s out.1
  marked : (marks out.1.1).isEmpty = false →
    ∃ r, out.1.2.1 = name d C r ∧ ∃ P : PlanFor hint d C o r out.1.1, Ear.Layer.Loaded C.rail P ∧
    ∃ hc : Carved (point d C out.1.1.2.1) (frameNames out.1) (frameRows out.1)
      (Separation.graph (split hint d C out.1.1.1 out.1.1.2.1)) out.1.2.2.2 P.B
      (Ear.Layer.need (Ear.Wiring.rooted C o)), Listed hc out.2.1 out.2.2

theorem Prepared.ready (h : Prepared hint d C o x s q) : Ready hint d C o x s (enrich q) := by
  refine ⟨h,?_⟩
  intro hm
  obtain ⟨r,hr,_,_,hh⟩ := h.rooted
  obtain ⟨P,hP,_,hp⟩ := hh hm
  let ht : Nontrivial (P.B.KeptV (Ear.Layer.need (Ear.Wiring.rooted C o))) :=
    ⟨⟨P.dummy,⟨P.B.root,.inl rfl⟩,fun he => P.apart (congrArg Subtype.val he)⟩⟩
  exact ⟨r,hr,P,hP,⟨h.spec.rows,hp⟩,@listed _ _ _ _ _ _ _ _ _ ht _ h.spec.linked.noCut⟩

theorem engine_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hs : s ⊆ pieces d)
    (hx : name d C x ∈ s) (ho : name d C o ∉ s)
    (hp : Ear.Prior C.exterior (partSet d C s) univ)
    (hr : Ear.Layer.Parents C.exterior (prescribed C.packing) (partSet d C s)) :
    Ready hint d C o x s (engine hint ((graphInput G,d),name d C o,name d C x,s)) :=
  (run_spec (hint:=hint) h hg hn hs hx ho hp hr).ready

theorem Prepared.present (h : Prepared hint d C o x s q)
    (hm : ∃ z ∈ partSet d C q.1.2.1, Ear.Wiring.rooted C o z) :
    (marks q.1).isEmpty = false := by
  obtain ⟨z,hz,ha⟩ := hm
  have h₁ := (h.mandatory (Ear.Layer.node ⟨z,hz⟩)).mpr ⟨_,rfl,ha⟩
  exact (Bool.not_eq_true' _).mp ((populated _).mpr ⟨_,h₁⟩)

end Poly.Layout.Dispatch
