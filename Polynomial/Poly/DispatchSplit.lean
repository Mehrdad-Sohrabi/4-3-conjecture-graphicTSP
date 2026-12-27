import Poly.DispatchPick

/-! # Physical labels and adjacency with a selected boundary contact -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

variable {α : Type} {e : α ↪ List Bool}
    {a : α → Record} {b c s : α → List ℕ} {p : α → Input} {z w : α → Pair}
    {r x y : α → ℕ} {A : α → Rows} {f : α → Frame}

def connect (hint : Pair) (p : Input) (s t : List ℕ) (z : Pair) : Link :=
  (z,atNode p.2 t (side hint p s z) z.1,atNode p.2 t (side hint p s z) z.2)

def network (hint : Pair) (p : Input) (s t : List ℕ) : Table :=
  ((0,0),0,1) :: ((exterior p).filter (active p.2 s t)).map (connect hint p s t)

@[fun_prop] theorem connect_time (hw : ComputableInPolyTime w e EP) (hp : ComputableInPolyTime p e EI)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL)
    (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun x => connect (w x) (p x) (b x) (c x) (z x)) e (encPair EP EP) := by
  unfold connect EP
  fun_prop

@[fun_prop] theorem network_time (hw : ComputableInPolyTime w e EP) (hp : ComputableInPolyTime p e EI)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL) :
    ComputableInPolyTime (fun x => network (w x) (p x) (b x) (c x)) e ET := by
  unfold network ET
  fun_prop

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t vs : List ℕ} {o r i j x : C.Piece} {f : Frame} {q : Result} {z : Pair} {A : Rows}

noncomputable def split (hint : Pair) (d : Record) (C : Cover G) (s t : List ℕ) :=
  Ear.Layer.pair C.exterior (partSet d C s) (partSet d C t) (divide hint d G C s)

theorem atNode_eq (h : Recorded d C) (t : List ℕ) (z : Edges d C s t) (v : Fin n) :
    atNode d t (side hint (graphInput G,d) s (code z.val)) v.val =
      point d C t (Separation.move none (Ear.raiseSide C.exterior (partSet d C s)
        (partSet d C t) (divide hint d G C s)) z (Ear.view (partSet d C t) (C.owner v))) := by
  have hh : t.contains (leader d v.val) ↔ C.owner v ∈ partSet d C t :=
    by rw [partSet,in_decode,name_owner h,List.contains_iff_mem]
  unfold atNode
  dsimp only
  by_cases hm : C.owner v ∈ partSet d C t
  · rw [ite_eq_left (hh.mpr hm),Ear.view_mem hm]
    simp [Separation.move,point,name_owner h]
  rw [ite_eq_right (mt hh.mp hm),Ear.view_none.mpr hm]
  unfold Separation.move Ear.raiseSide divide
  split_ifs <;> simp_all [point]

noncomputable def edgeCode (hint : Pair) (d : Record) (C : Cover G) (s t : List ℕ) :
    Option (Edges d C s t) → Link
  | none => ((0,0),0,1)
  | some z => connect hint (graphInput G,d) s t (code z.val)

theorem network_mem (h : Recorded d C) {z : Link} :
    z ∈ network hint (graphInput G,d) s t ↔ ∃ e, edgeCode hint d C s t e = z := by
  rw [network,List.mem_cons,List.mem_map]
  constructor
  · rintro (rfl|⟨u,hu,rfl⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨he,ha⟩ := List.mem_filter.mp hu
    obtain ⟨v,rfl⟩ := (in_exterior h).mp he
    exact ⟨some ⟨v,(active_iff h _ _ _).mp ha⟩,rfl⟩
  rintro ⟨(_|v),rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,List.mem_filter.mpr ⟨code_mem h v.val,(active_iff h _ _ _).mpr v.property⟩,rfl⟩

theorem endpoints (h : Recorded d C) (e : Option (Edges d C s t)) :
    let L := split hint d C s t
    let j := point d C t
    let p := (edgeCode hint d C s t e).2
    p = (j (L.a e),j (L.b e)) ∨ p = (j (L.b e),j (L.a e)) := by
  cases e with
  | none => exact .inl rfl
  | some z =>
    let a := z.val.val.1
    let b := z.val.val.2
    let q := side hint (graphInput G,d) s (code z.val)
    change (atNode d t q (code z.val).1,atNode d t q (code z.val).2) = _ ∨
      (atNode d t q (code z.val).1,atNode d t q (code z.val).2) = _
    by_cases hl : a.val < b.val
    · have he : code z.val = (a.val,b.val) := ite_eq_left hl
      rw [he]
      exact .inl (Prod.ext (atNode_eq (hint:=hint) h t z a) (atNode_eq (hint:=hint) h t z b))
    have he : code z.val = (b.val,a.val) := ite_eq_right hl
    rw [he]
    exact .inr (Prod.ext (atNode_eq (hint:=hint) h t z b) (atNode_eq (hint:=hint) h t z a))

theorem join_test (h : Recorded d C) (x y : Points d C t) :
    joined (network hint (graphInput G,d) s t) (point d C t x) (point d C t y) ↔
      (Separation.graph (split hint d C s t)).Adj x y := by
  let L := split hint d C s t
  let J := point d C t
  have hi := point_inj h t
  simp only [joined,Bool.and_eq_true,bne_iff_ne,hi.ne_iff,List.any_eq_true,
    Bool.or_eq_true,beq_iff_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,hz,ht⟩
    obtain ⟨u,rfl⟩ := (network_mem (hint:=hint) h).mp hz
    refine ⟨u,?_⟩
    rcases endpoints (hint:=hint) h u with he|he <;> rw [he] at ht <;>
      simp only [Prod.mk.injEq,hi.eq_iff] at ht
    · exact ht
    exact ht.elim (fun hh => .inr hh.symm) (fun hh => .inl hh.symm)
  rintro ⟨u,hu⟩
  refine ⟨_,(network_mem (hint:=hint) h).mpr ⟨u,rfl⟩,?_⟩
  rcases endpoints (hint:=hint) h u with he|he <;> rw [he] <;>
    simp only [Prod.mk.injEq,hi.eq_iff]
  · exact hu
  exact hu.elim (fun hh => .inr hh.symm) (fun hh => .inl hh.symm)

theorem split_read (h : Recorded d C) (ht : t ⊆ pieces d) (s : List ℕ) :
    Read (point d C t) (nodes t) (rows (order d + 2) (network hint (graphInput G,d) s t))
      (Separation.graph (split hint d C s t)) :=
  ⟨point_inj h t,point_names h ht,fun x y =>
    (row_joined (point_lt h ht x) (point_lt h ht y) _).trans (join_test (hint:=hint) h _ _)⟩

theorem pool_mem (h : Recorded d C) (x y : Points d C t) :
    z ∈ pool (network hint (graphInput G,d) s t) (point d C t x) (point d C t y) ↔
      ∃ e, (split hint d C s t).joins e x y ∧ (edgeCode hint d C s t e).1 = z := by
  have eq (e : Option (Edges d C s t)) :
      ((edgeCode hint d C s t e).2 = (point d C t x,point d C t y) ∨
       (edgeCode hint d C s t e).2 = (point d C t y,point d C t x)) ↔
        (split hint d C s t).joins e x y := by
    rcases endpoints (hint:=hint) h e with he|he <;> rw [he] <;>
      simp only [Prod.mk.injEq,(point_inj h t).eq_iff,Ends.joins] <;> tauto
  simp only [pool,List.mem_map,List.mem_filter,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨v,⟨hv,hv'⟩,hz⟩
    obtain ⟨e,rfl⟩ := (network_mem (hint:=hint) h).mp hv
    exact ⟨e,(eq e).mp hv',hz⟩
  rintro ⟨e,he,hz⟩
  exact ⟨_,⟨(network_mem (hint:=hint) h).mpr ⟨e,rfl⟩,(eq e).mpr he⟩,hz⟩

theorem prefer_eq (h : Recorded d C) (r : C.Piece) (x y : Points d C t)
    (v : Edges d C s t) (hj : (split hint d C s t).joins (some v) x y)
    (hz : C.rail.label (Ear.Layer.fold r x) (Ear.Layer.fold r y) = some v.val) :
    prefer d (network hint (graphInput G,d) s t) (name d C r) (point d C t x) (point d C t y) =
      code v.val := by
  obtain ⟨ha,hj'⟩ := marked_rail hz
  unfold prefer
  dsimp only
  rw [low_eq,low_eq,rail_eq h ha hz hj']
  exact ite_eq_left (List.contains_iff_mem.mpr ((pool_mem (hint:=hint) h x y).mpr ⟨some v,hj,rfl⟩))

theorem prefer_spec (h : Recorded d C) (s : List ℕ) (r : C.Piece) (x y : Points d C t) :
    ∃ e, ((Separation.graph (split hint d C s t)).Adj x y →
      (split hint d C s t).joins e x y ∧
      prefer d (network hint (graphInput G,d) s t) (name d C r) (point d C t x) (point d C t y) =
        (edgeCode hint d C s t e).1) ∧
    ∀ v : Edges d C s t, (split hint d C s t).joins (some v) x y →
      C.rail.label (Ear.Layer.fold r x) (Ear.Layer.fold r y) = some v.val → e = some v := by
  by_cases hm : ∃ v : Edges d C s t, (split hint d C s t).joins (some v) x y ∧
      C.rail.label (Ear.Layer.fold r x) (Ear.Layer.fold r y) = some v.val
  · obtain ⟨v,hj,hz⟩ := hm
    exact ⟨some v,fun _ => ⟨hj,prefer_eq (hint:=hint) h r x y v hj hz⟩,
      fun u _ hu => congrArg some (Subtype.ext (Option.some.inj (hz.symm.trans hu)))⟩
  by_cases ha : (Separation.graph (split hint d C s t)).Adj x y
  · obtain ⟨e,he⟩ := ha.2
    have hh : prefer d (network hint (graphInput G,d) s t) (name d C r) (point d C t x) (point d C t y)
        ∈ pool (network hint (graphInput G,d) s t) (point d C t x) (point d C t y) := by
      unfold prefer
      dsimp only
      split
      · exact List.contains_iff_mem.mp (by assumption)
      exact head_witness _ ⟨_,(pool_mem (hint:=hint) h x y).mpr ⟨e,he,rfl⟩⟩
    obtain ⟨u,hu,hz⟩ := (pool_mem (hint:=hint) h x y).mp hh
    exact ⟨u,fun _ => ⟨hu,hz.symm⟩,fun v hj hv => (hm ⟨v,hj,hv⟩).elim⟩
  exact ⟨none,fun hh => (ha hh).elim,fun v hj hv => (hm ⟨v,hj,hv⟩).elim⟩

end Poly.Layout.Dispatch
