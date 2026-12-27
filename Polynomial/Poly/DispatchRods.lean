import Poly.DispatchSplit

/-! # Inserting prescribed rails after the boundary contact changes -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

variable {α : Type} {e : α ↪ List Bool}
    {a : α → Record} {b c s : α → List ℕ} {p : α → Input} {z w : α → Pair}
    {r x y : α → ℕ} {A : α → Rows} {f : α → Frame}

def proxy (hint : Pair) (p : Input) (s : List ℕ) (r v : ℕ) :=
  if side hint p s (rail p.2 (low r v) r) then 1 else 0

def rod (hint : Pair) (p : Input) (s : List ℕ) (A : Rows) (r x y : ℕ) :=
  (row A x).contains y && (low r x == low r y ||
    ((row (forest p.2) (low r x)).contains (low r y) &&
    (low r x != r || x == proxy hint p s r y) && (low r y != r || y == proxy hint p s r x)))

def rods (hint : Pair) (p : Input) (s : List ℕ) (A : Rows) (r : ℕ) :=
  let v := List.range (order p.2 + 2)
  v.map fun x => v.filter (rod hint p s A r x)

@[fun_prop] theorem proxy_time (hw : ComputableInPolyTime w e EP) (hp : ComputableInPolyTime p e EI)
    (hs : ComputableInPolyTime s e EL) (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => proxy (w t) (p t) (s t) (r t) (x t)) e encUnary := by
  unfold proxy
  fun_prop

@[fun_prop] theorem rod_time (hw : ComputableInPolyTime w e EP) (hp : ComputableInPolyTime p e EI)
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime A e ER)
    (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => rod (w t) (p t) (s t) (A t) (r t) (x t) (y t)) e encBool := by
  have hf := forest_time.comp hp.snd'
  unfold rod
  fun_prop

@[fun_prop] theorem rods_time (hw : ComputableInPolyTime w e EP) (hp : ComputableInPolyTime p e EI)
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime A e ER)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun t => rods (w t) (p t) (s t) (A t) (r t)) e ER := by
  unfold rods ER EL
  dsimp only
  fun_prop

def source (hint : Pair) (p : Input) (f : Frame) (r : ℕ) : Growth.Data :=
  let A := f.2.2.2.2.2.1
  ((A,rods hint p f.1 A r,0),f.2.2.2.1)

def orient (hint : Pair) (p : Input) (f : Frame) (r : ℕ) :=
  directed (Growth.sweep (source hint p f r)) 1 ((marks f).headD 0)

@[fun_prop] theorem source_time (hw : ComputableInPolyTime w e EP) (hp : ComputableInPolyTime p e EI)
    (hf : ComputableInPolyTime f e EF) (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun t => source (w t) (p t) (f t) (r t)) e Growth.ED := by
  have ha := hf.snd'.snd'.snd'.snd'.snd'.fst'
  exact (ha.prod ((rods_time hw hp hf.fst' ha hr).prod (const 0))).prod hf.snd'.snd'.snd'.fst'

theorem orient_time (hw : ComputableInPolyTime w e EP) (hp : ComputableInPolyTime p e EI)
    (hf : ComputableInPolyTime f e EF) (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun t => orient (w t) (p t) (f t) (r t)) e EW :=
  directed_time (Growth.sweep_time.comp (source_time hw hp hf hr)) (const 1)
    (listHeadDWithInput (marks_time hf) (const 0))

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t vs : List ℕ} {o r i j x : C.Piece} {f : Frame} {q : Result} {z : Pair} {A : Rows}

theorem proxy_eq (h : Recorded d C) (s : List ℕ) (x : Points d C t)
    (he : (prescribed C.packing).Adj (Ear.Layer.fold r x) r) :
    proxy hint (graphInput G,d) s (name d C r) (point d C t x) =
      point d C t (Ear.Layer.pick C.rail r (divide hint d G C s) x) := by
  obtain ⟨u,hu,hj⟩ := C.rail.joins _ _ he
  rw [proxy,low_eq]
  dsimp only
  rw [rail_eq h he hu hj,Ear.Layer.pick,hu]
  change _ = point d C t (if side hint (graphInput G,d) s (code u) then
    Ear.Layer.rightRoot _ else Ear.Layer.leftRoot _)
  cases hb : side hint (graphInput G,d) s (code u) <;> rfl

noncomputable def rails (hint : Pair) (d : Record) (C : Cover G) (s t : List ℕ) (r : C.Piece) :=
  Ear.Layer.rods (prescribed C.packing) r (Separation.graph (split hint d C s t))
    (Ear.Layer.pick C.rail r (divide hint d G C s))

theorem rod_read (h : Recorded d C) (ht : t ⊆ pieces d)
    (ha : Read (point d C t) vs A (Separation.graph (split hint d C s t))) (r : C.Piece) :
    Read (point d C t) vs (rods hint (graphInput G,d) s A (name d C r)) (rails hint d C s t r) := by
  refine ⟨ha.inj,ha.names,?_⟩
  intro x y
  let u : Fin (order d + 2) := ⟨_,point_lt h ht x⟩
  unfold rods
  dsimp only
  rw [row_range _ u,List.mem_filter,and_iff_right (List.mem_range.mpr (point_lt h ht y))]
  simp only [u,rod,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,ha.adj,
    low_eq,forest_mem h,bne_iff_ne,beq_iff_eq,(name_inj h).eq_iff,ne_eq]
  refine and_congr_right fun _ => or_congr Iff.rfl ?_
  rw [and_assoc]
  refine and_congr_right fun hf => ?_
  constructor
  · rintro ⟨hx,hy⟩
    constructor
    · intro hx'
      exact ha.inj ((hx.resolve_left (not_not.mpr hx')).trans
        (proxy_eq (hint:=hint) h s y (by rw [hx'] at hf; exact hf.symm)))
    intro hy'
    exact ha.inj ((hy.resolve_left (not_not.mpr hy')).trans
      (proxy_eq (hint:=hint) h s x (by rw [hy'] at hf; exact hf)))
  rintro ⟨hx,hy⟩
  constructor
  · by_cases hx' : Ear.Layer.fold r x = r
    · exact .inr ((congrArg (point d C t) (hx hx')).trans (proxy_eq (hint:=hint) h s y (by rw [hx'] at hf; exact hf.symm)).symm)
    exact .inl hx'
  by_cases hy' : Ear.Layer.fold r y = r
  · exact .inr ((congrArg (point d C t) (hy hy')).trans (proxy_eq (hint:=hint) h s x (by rw [hy'] at hf; exact hf)).symm)
  exact .inl hy'

end Poly.Layout.Dispatch
