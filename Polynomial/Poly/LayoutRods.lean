import Poly.LayoutGrowthTree

/-! # Lifting the prescribed rails to the correct copy of the root

The physical endpoints of the prescribed edge determine the split side.
This is needed because several distinct physical labels can join the
same two members.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def low (r v : ℕ) := if v < 2 then r else v-2

def rail (d : Record) (i j : ℕ) := sorted (site d i j) (site d j i)

def proxy (p : Input) (s : List ℕ) (r v : ℕ) :=
  if request p s (rail p.2 (low r v) r) then 1 else 0

def rod (p : Input) (s : List ℕ) (A : Rows) (r x y : ℕ) :=
  (row A x).contains y && (low r x == low r y ||
    ((row (forest p.2) (low r x)).contains (low r y) &&
    (low r x != r || x == proxy p s r y) && (low r y != r || y == proxy p s r x)))

def rods (p : Input) (s : List ℕ) (A : Rows) (r : ℕ) :=
  let v := List.range (order p.2 + 2)
  v.map fun x => v.filter (rod p s A r x)

variable {α : Type} {e : α ↪ List Bool} {a : α → Record}
    {p : α → Input} {s : α → List ℕ} {A : α → Rows} {r x y : α → ℕ}

@[fun_prop] theorem low_time (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => low (r t) (x t)) e encUnary := by unfold low; fun_prop

@[fun_prop] theorem rail_time (ha : ComputableInPolyTime a e ERecord)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => rail (a t) (x t) (y t)) e EP := by
  unfold rail sorted EP
  fun_prop

@[fun_prop] theorem proxy_time (hp : ComputableInPolyTime p e EI)
    (hs : ComputableInPolyTime s e EL) (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => proxy (p t) (s t) (r t) (x t)) e encUnary := by
  unfold proxy
  fun_prop

@[fun_prop] theorem rod_time (hp : ComputableInPolyTime p e EI)
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime A e ER)
    (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => rod (p t) (s t) (A t) (r t) (x t) (y t)) e encBool := by
  have hf := forest_time.comp hp.snd'
  unfold rod
  fun_prop

@[fun_prop] theorem rods_time (hp : ComputableInPolyTime p e EI)
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime A e ER)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun t => rods (p t) (s t) (A t) (r t)) e ER := by
  unfold rods ER EL
  dsimp only
  fun_prop

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t vs : List ℕ} {A : Rows} {r i j : C.Piece}

theorem rail_eq (h : Recorded d C) (he : (prescribed C.packing).Adj i j)
    {u} (hu : C.rail.label i j = some u) (hj : C.exterior.joins u i j) :
    rail d (name d C i) (name d C j) = code u := by
  rw [rail,site_of_rail h he hu,site_of_rail h he.symm ((C.rail.symm _ _).trans hu)]
  rcases hj with ⟨ha,hb⟩|⟨ha,hb⟩
  · change part C.packing u.val.1 = i at ha
    change part C.packing u.val.2 = j at hb
    have hne : part C.packing u.val.1 ≠ j := fun hh => he.ne (ha.symm.trans hh)
    simp [Cover.contact,ha,code,he.ne]
  change part C.packing u.val.1 = j at ha
  change part C.packing u.val.2 = i at hb
  simp [Cover.contact,ha,he.ne.symm,code,sorted_comm u.val.2.val u.val.1.val]

theorem low_eq (r : C.Piece) (x : Points d C t) :
    low (name d C r) (point d C t x) = name d C (Ear.Layer.fold r x) := by
  rcases x with (_|_|i) <;> simp [low,point,Ear.Layer.fold]

theorem proxy_eq (h : Recorded d C) (s : List ℕ) (x : Points d C t)
    (he : (prescribed C.packing).Adj (Ear.Layer.fold r x) r) :
    proxy (graphInput G,d) s (name d C r) (point d C t x) =
      point d C t (Ear.Layer.pick C.rail r (sides d G C s) x) := by
  obtain ⟨u,hu,hj⟩ := C.rail.joins _ _ he
  rw [proxy,low_eq]
  dsimp only
  rw [rail_eq h he hu hj,Ear.Layer.pick,hu]
  change _ = point d C t (if request (graphInput G,d) s (code u) then
    Ear.Layer.rightRoot _ else Ear.Layer.leftRoot _)
  cases hb : request (graphInput G,d) s (code u) <;> rfl

noncomputable def rails (d : Record) (C : Cover G) (s t : List ℕ) (r : C.Piece) :=
  Ear.Layer.rods (prescribed C.packing) r (Separation.graph (split d C s t))
    (Ear.Layer.pick C.rail r (sides d G C s))

theorem rod_read (h : Recorded d C) (ht : t ⊆ pieces d)
    (ha : Read (point d C t) vs A (Separation.graph (split d C s t))) (r : C.Piece) :
    Read (point d C t) vs (rods (graphInput G,d) s A (name d C r)) (rails d C s t r) := by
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
        (proxy_eq h s y (by rw [hx'] at hf; exact hf.symm)))
    intro hy'
    exact ha.inj ((hy.resolve_left (not_not.mpr hy')).trans
      (proxy_eq h s x (by rw [hy'] at hf; exact hf)))
  rintro ⟨hx,hy⟩
  constructor
  · by_cases hx' : Ear.Layer.fold r x = r
    · exact .inr ((congrArg (point d C t) (hx hx')).trans (proxy_eq h s y (by rw [hx'] at hf; exact hf.symm)).symm)
    exact .inl hx'
  by_cases hy' : Ear.Layer.fold r y = r
  · exact .inr ((congrArg (point d C t) (hy hy')).trans (proxy_eq h s x (by rw [hy'] at hf; exact hf)).symm)
  exact .inl hy'

end Poly.Layout
