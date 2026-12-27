import Poly.LayoutRequests

/-! # Physical labels and duplicated root of one split block

The table stores a distinct physical key for each retained edge, and
the two new endpoints at which it occurs. The joining edge of the two
copies of the root uses a key impossible for a loopless input graph.
Names 0 and 1 are reserved for these copies.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Link := Pair × Pair
abbrev Table := List Link
abbrev ET := encList (encPair EP EP)

def active (d : Record) (s t : List ℕ) (z : Pair) :=
  let i := leader d z.1
  let j := leader d z.2
  (s.contains i || s.contains j) && (!(s.contains i) || t.contains i)
    && (!(s.contains j) || t.contains j)

def atNode (d : Record) (t : List ℕ) (b : Bool) (x : ℕ) :=
  let i := leader d x
  if t.contains i then i + 2 else if b then 1 else 0

def connect (p : Input) (s t : List ℕ) (z : Pair) : Link :=
  (z,atNode p.2 t (request p s z) z.1,atNode p.2 t (request p s z) z.2)

def network (p : Input) (s t : List ℕ) : Table :=
  ((0,0),0,1) :: ((exterior p).filter (active p.2 s t)).map (connect p s t)

def nodes (t : List ℕ) := 0 :: 1 :: t.map fun i => i + 2

variable {α : Type} {e : α ↪ List Bool}
    {a : α → Record} {b c : α → List ℕ} {p : α → Input} {z : α → Pair}
    {i : α → ℕ} {q : α → Bool}

@[fun_prop] theorem active_time (ha : ComputableInPolyTime a e ERecord)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL)
    (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun x => active (a x) (b x) (c x) (z x)) e encBool := by
  unfold active
  dsimp only
  fun_prop

@[fun_prop] theorem atNode_time (ha : ComputableInPolyTime a e ERecord)
    (hc : ComputableInPolyTime c e EL) (hq : ComputableInPolyTime q e encBool)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => atNode (a x) (c x) (q x) (i x)) e encUnary := by
  unfold atNode
  dsimp only
  fun_prop

@[fun_prop] theorem connect_time (hp : ComputableInPolyTime p e EI)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL)
    (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun x => connect (p x) (b x) (c x) (z x)) e (encPair EP EP) := by
  unfold connect EP
  fun_prop

@[fun_prop] theorem network_time (hp : ComputableInPolyTime p e EI)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL) :
    ComputableInPolyTime (fun x => network (p x) (b x) (c x)) e ET := by
  unfold network ET
  fun_prop

@[fun_prop] theorem nodes_time (hc : ComputableInPolyTime c e EL) :
    ComputableInPolyTime (fun x => nodes (c x)) e EL := by
  unfold nodes EL
  fun_prop

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {u : Edge C.packing G}

noncomputable abbrev partSet (d : Record) (C : Cover G) (s : List ℕ) := decode (name d C) s
abbrev Edges (d : Record) (C : Cover G) (s t : List ℕ) :=
  Ear.Live C.exterior (partSet d C s) (partSet d C t)
abbrev Points (d : Record) (C : Cover G) (t : List ℕ) :=
  Ear.Layer.Pt (partSet d C t)
noncomputable def split (d : Record) (C : Cover G) (s t : List ℕ) :=
  Ear.Layer.pair C.exterior (partSet d C s) (partSet d C t) (sides d G C s)

theorem active_iff (h : Recorded d C) (s t : List ℕ) (u : Edge C.packing G) :
    active d s t (code u) ↔ Ear.live C.exterior (partSet d C s) (partSet d C t) u := by
  have hh (i j : ℕ) : active d s t (i,j) ↔
      (leader d i ∈ s ∨ leader d j ∈ s) ∧
      (leader d i ∈ s → leader d i ∈ t) ∧ (leader d j ∈ s → leader d j ∈ t) := by
    simp [active,and_assoc,imp_iff_not_or]
  change _ ↔ (C.owner u.val.1 ∈ partSet d C s ∨ C.owner u.val.2 ∈ partSet d C s) ∧
    (C.owner u.val.1 ∈ partSet d C s → C.owner u.val.1 ∈ partSet d C t) ∧
    (C.owner u.val.2 ∈ partSet d C s → C.owner u.val.2 ∈ partSet d C t)
  simp only [partSet,in_decode,name_owner h]
  unfold code sorted
  split
  · exact hh _ _
  rw [hh,or_comm,and_comm (a:=(leader d _ ∈ s → leader d _ ∈ t))]

noncomputable def point (d : Record) (C : Cover G) (t : List ℕ) : Points d C t → ℕ
  | none => 1
  | some none => 0
  | some (some i) => name d C i.val + 2

theorem point_inj (h : Recorded d C) (t : List ℕ) :
    Function.Injective (point d C t) := by
  rintro (_|_|x) (_|_|y) he <;> simp only [point] at he
  all_goals try rfl
  all_goals try omega
  have hxy : x = y := Subtype.ext (name_inj h (Nat.add_right_cancel he))
  rw [hxy]

theorem point_names (h : Recorded d C) (ht : t ⊆ pieces d) (i : ℕ) :
    i ∈ nodes t ↔ ∃ v, point d C t v = i := by
  simp only [nodes,List.mem_cons,List.mem_map]
  constructor
  · rintro (rfl|rfl|⟨j,hj,rfl⟩)
    · exact ⟨some none,rfl⟩
    · exact ⟨none,rfl⟩
    obtain ⟨k,rfl⟩ := (mem_pieces h).mp (ht hj)
    exact ⟨some (some ⟨k,in_decode.mpr hj⟩),rfl⟩
  rintro ⟨(_|_|v),rfl⟩
  · exact .inr (.inl rfl)
  · exact .inl rfl
  exact .inr (.inr ⟨_,in_decode.mp v.property,rfl⟩)

theorem atNode_eq (h : Recorded d C) (t : List ℕ) (z : Edges d C s t) (v : Fin n) :
    atNode d t (request (graphInput G,d) s (code z.val)) v.val =
      point d C t (Separation.move none (Ear.raiseSide C.exterior (partSet d C s)
        (partSet d C t) (sides d G C s)) z (Ear.view (partSet d C t) (C.owner v))) := by
  have hh : t.contains (leader d v.val) ↔ C.owner v ∈ partSet d C t :=
    by rw [partSet,in_decode,name_owner h,List.contains_iff_mem]
  unfold atNode
  dsimp only
  by_cases hm : C.owner v ∈ partSet d C t
  · rw [ite_eq_left (hh.mpr hm),Ear.view_mem hm]
    simp [Separation.move,point,name_owner h]
  rw [ite_eq_right (mt hh.mp hm),Ear.view_none.mpr hm]
  unfold Separation.move Ear.raiseSide sides
  split_ifs <;> simp_all [point]

noncomputable def edgeCode (d : Record) (C : Cover G) (s t : List ℕ) :
    Option (Edges d C s t) → Link
  | none => ((0,0),0,1)
  | some z => connect (graphInput G,d) s t (code z.val)

theorem network_mem (h : Recorded d C) {z : Link} :
    z ∈ network (graphInput G,d) s t ↔ ∃ e, edgeCode d C s t e = z := by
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
    let L := split d C s t
    let j := point d C t
    let p := (edgeCode d C s t e).2
    p = (j (L.a e),j (L.b e)) ∨ p = (j (L.b e),j (L.a e)) := by
  cases e with
  | none => exact .inl rfl
  | some z =>
    let a := z.val.val.1
    let b := z.val.val.2
    let q := request (graphInput G,d) s (code z.val)
    change (atNode d t q (code z.val).1,atNode d t q (code z.val).2) = _ ∨
      (atNode d t q (code z.val).1,atNode d t q (code z.val).2) = _
    by_cases hl : a.val < b.val
    · have he : code z.val = (a.val,b.val) := ite_eq_left hl
      rw [he]
      exact .inl (Prod.ext (atNode_eq h t z a) (atNode_eq h t z b))
    have he : code z.val = (b.val,a.val) := ite_eq_right hl
    rw [he]
    exact .inr (Prod.ext (atNode_eq h t z b) (atNode_eq h t z a))

end Poly.Layout
