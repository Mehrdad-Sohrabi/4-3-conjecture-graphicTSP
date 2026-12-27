import Poly.ArcRunCenter

/-! # The graph of all host edges in a recorded member -/
namespace Poly.ArcHost
open Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}

def fullRoom (p : Layout.Input) (i : ℕ) : MGraph :=
  let s := vertices p.2 i
  ⟨s,(edgesOfInput p.1).filter fun e =>
    s.contains e.1 && s.contains e.2⟩

theorem fullRoom_time : ComputableInPolyTime (fun z : Layout.Input × ℕ => fullRoom z.1 z.2)
    (encPair Layout.EI encUnary) encMGraph := by
  have hg := (fst Layout.EI encUnary).fst'
  have hd := (fst Layout.EI encUnary).snd'
  have hs := row_time (fibers_time.comp hd) (snd _ _)
  unfold fullRoom vertices
  apply GraphicTSP.Matching.mk' hs
  unfold Layout.EI encInstance
  fun_prop

theorem in_fullRoom (h : Recorded d C) (k : C.Piece) (i j : Fin n) :
    (i.val,j.val) ∈ (fullRoom (graphInput G,d) (name d C k)).edges ↔
    i < j ∧ i ∈ fiber k ∧ j ∈ fiber k ∧ G.Adj i j := by
  have he (v : Fin n) : v.val ∈ vertices d (name d C k) ↔ v ∈ fiber k := by
    rw [← (vertex_spec h k).2,mem_elems]
  simp only [fullRoom,List.mem_filter,edge_iff,Bool.and_eq_true,List.contains_iff_mem,he]
  tauto

theorem fullRoom_inside (h : Recorded d C) (k : C.Piece) :
    Inside G (fiber k) (fullRoom (graphInput G,d) (name d C k)) := by
  obtain ⟨hv,hs⟩ := vertex_spec h k
  refine ⟨⟨hv.1,?_⟩,hv.2,hs,?_⟩
  · intro e he
    obtain ⟨i,j,hl,_,rfl⟩ := (mem_edgesOfInput_graphInput _).mp (List.mem_filter.mp he).1
    obtain ⟨_,hi,hj,_⟩ := (in_fullRoom h k i j).mp he
    exact ⟨mem_elems.mp (hs.symm ▸ hi),mem_elems.mp (hs.symm ▸ hj),(Fin.lt_def.mp hl).ne⟩
  intro i j he
  exact (edge_iff _ _).mp (List.mem_filter.mp he).1 |>.2

theorem ascending (h : Recorded d C) (k : C.Piece)
    (e : (fullRoom (graphInput G,d) (name d C k)).Edge) :
    (fullRoom_inside h k).a e < (fullRoom_inside h k).b e :=
  ((in_fullRoom h k _ _).mp ((fullRoom (graphInput G,d) (name d C k)).edges.get_mem e)).1

open Poly.Unlock.Register


theorem fullRoom_full (h : Recorded d C) (k : C.Piece) : Full (fullRoom_inside h k) G := by
  intro x y hxy
  let H := fullRoom (graphInput G,d) (name d C k)
  let z := fullRoom_inside h k
  have edge (i j : ↥(fiber k)) (hl : i.val < j.val) (ha : G.Adj i.val j.val) :
      ∃ e : H.Edge, i.val = z.a e ∧ j.val = z.b e := by
    obtain ⟨e,he⟩ := List.mem_iff_get.mp
      ((in_fullRoom h k i.val j.val).mpr ⟨hl,i.property,j.property,ha⟩)
    exact ⟨e,Fin.ext (congrArg Prod.fst he.symm),Fin.ext (congrArg Prod.snd he.symm)⟩
  have hx : ∃ e : H.Edge, Joins z x.val y.val e := by
    rcases lt_or_gt_of_ne hxy.ne with hl | hl
    · obtain ⟨e,he⟩ := edge x y hl hxy
      exact ⟨e,.inl he⟩
    obtain ⟨e,he⟩ := edge y x hl hxy.symm
    exact ⟨e,.inr he⟩
  obtain ⟨e,he⟩ := hx
  refine ⟨e,he,?_⟩
  intro f hf
  change Joins z x.val y.val f at hf
  have ha : z.a f < z.b f := ascending h k f
  have hb : z.a e < z.b e := ascending h k e
  have eq : z.a f = z.a e ∧ z.b f = z.b e := by
    unfold Joins at he hf
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hf with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
      first | exact ⟨h3.symm.trans h1,h4.symm.trans h2⟩ | omega
  have hn : H.edges.Nodup := (nodup_edgesOfInput _).filter _
  exact hn.get_inj_iff.mp (Prod.ext (congrArg Fin.val eq.1) (congrArg Fin.val eq.2))

end Poly.ArcHost
