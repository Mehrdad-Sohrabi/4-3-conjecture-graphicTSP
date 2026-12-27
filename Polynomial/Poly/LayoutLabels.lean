import Poly.LayoutTrunk

/-! # Choosing the preferred physical labels on the split host -/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def pool (L : Table) (x y : ℕ) :=
  (L.filter fun e => e.2 == (x,y) || e.2 == (y,x)).map Prod.fst

def prefer (d : Record) (L : Table) (r x y : ℕ) :=
  let s := pool L x y
  let z := rail d (low r x) (low r y)
  if s.contains z then z else s.headD (0,0)

variable {α : Type} {e : α ↪ List Bool} {a : α → Record}
    {L : α → Table} {r x y : α → ℕ}

@[fun_prop] theorem pool_time (hl : ComputableInPolyTime L e ET)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => pool (L t) (x t) (y t)) e EE := by
  unfold pool EE
  fun_prop

@[fun_prop] theorem prefer_time (hd : ComputableInPolyTime a e ERecord)
    (hl : ComputableInPolyTime L e ET) (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => prefer (a t) (L t) (r t) (x t) (y t)) e EP := by
  unfold prefer EP
  dsimp only
  fun_prop

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {r i j : C.Piece} {u : Edge C.packing G} {z : Pair}

theorem pool_mem (h : Recorded d C) (x y : Points d C t) :
    z ∈ pool (network (graphInput G,d) s t) (point d C t x) (point d C t y) ↔
      ∃ e, (split d C s t).joins e x y ∧ (edgeCode d C s t e).1 = z := by
  have eq (e : Option (Edges d C s t)) :
      ((edgeCode d C s t e).2 = (point d C t x,point d C t y) ∨
       (edgeCode d C s t e).2 = (point d C t y,point d C t x)) ↔
        (split d C s t).joins e x y := by
    rcases endpoints h e with he|he <;> rw [he] <;>
      simp only [Prod.mk.injEq,(point_inj h t).eq_iff,Ends.joins] <;> tauto
  simp only [pool,List.mem_map,List.mem_filter,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨v,⟨hv,hv'⟩,hz⟩
    obtain ⟨e,rfl⟩ := (network_mem h).mp hv
    exact ⟨e,(eq e).mp hv',hz⟩
  rintro ⟨e,he,hz⟩
  exact ⟨_,⟨(network_mem h).mpr ⟨e,rfl⟩,(eq e).mpr he⟩,hz⟩

theorem marked_rail (hz : C.rail.label i j = some u) :
    (prescribed C.packing).Adj i j ∧ C.exterior.joins u i j := by
  change C.pickMark (C.marked i j) = some u at hz
  by_cases hm : ∃ e, C.marked i j e
  · rw [Cover.pickMark,dite_eq_left hm] at hz
    have he : C.marked i j u := (Option.some.inj hz) ▸ hm.choose_spec
    have hn := Contraction.loopless (M:=C.packing) (G:=G) u
    refine ⟨?_,he.1⟩
    rcases he.1 with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [← ha,← hb]; exact collapse _ he.2 hn
    rw [← ha,← hb]; exact (collapse _ he.2 hn).symm
  simp [Cover.pickMark,hm] at hz

theorem prefer_eq (h : Recorded d C) (r : C.Piece) (x y : Points d C t)
    (v : Edges d C s t) (hj : (split d C s t).joins (some v) x y)
    (hz : C.rail.label (Ear.Layer.fold r x) (Ear.Layer.fold r y) = some v.val) :
    prefer d (network (graphInput G,d) s t) (name d C r) (point d C t x) (point d C t y) =
      code v.val := by
  obtain ⟨ha,hj'⟩ := marked_rail hz
  unfold prefer
  dsimp only
  rw [low_eq,low_eq,rail_eq h ha hz hj']
  exact ite_eq_left (List.contains_iff_mem.mpr ((pool_mem h x y).mpr ⟨some v,hj,rfl⟩))

theorem prefer_spec (h : Recorded d C) (s : List ℕ) (r : C.Piece) (x y : Points d C t) :
    ∃ e, ((Separation.graph (split d C s t)).Adj x y →
      (split d C s t).joins e x y ∧
      prefer d (network (graphInput G,d) s t) (name d C r) (point d C t x) (point d C t y) =
        (edgeCode d C s t e).1) ∧
    ∀ v : Edges d C s t, (split d C s t).joins (some v) x y →
      C.rail.label (Ear.Layer.fold r x) (Ear.Layer.fold r y) = some v.val → e = some v := by
  by_cases hm : ∃ v : Edges d C s t, (split d C s t).joins (some v) x y ∧
      C.rail.label (Ear.Layer.fold r x) (Ear.Layer.fold r y) = some v.val
  · obtain ⟨v,hj,hz⟩ := hm
    exact ⟨some v,fun _ => ⟨hj,prefer_eq h r x y v hj hz⟩,
      fun u _ hu => congrArg some (Subtype.ext (Option.some.inj (hz.symm.trans hu)))⟩
  by_cases ha : (Separation.graph (split d C s t)).Adj x y
  · obtain ⟨e,he⟩ := ha.2
    have hh : prefer d (network (graphInput G,d) s t) (name d C r) (point d C t x) (point d C t y)
        ∈ pool (network (graphInput G,d) s t) (point d C t x) (point d C t y) := by
      unfold prefer
      dsimp only
      split
      · exact List.contains_iff_mem.mp (by assumption)
      exact head_witness _ ⟨_,(pool_mem h x y).mpr ⟨e,he,rfl⟩⟩
    obtain ⟨u,hu,hz⟩ := (pool_mem h x y).mp hh
    exact ⟨u,fun _ => ⟨hu,hz.symm⟩,fun v hj hv => (hm ⟨v,hj,hv⟩).elim⟩
  exact ⟨none,fun hh => (ha hh).elim,fun v hj hv => (hm ⟨v,hj,hv⟩).elim⟩

end Poly.Layout
