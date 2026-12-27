import Poly.WeaveGate
import Poly.SortedDictionary

/-! # Computing the internal labelled graph of each actual member -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}

def vertices (d : Record) (i : ℕ) := row (fibers d) i
def room (p : Layout.Input) (i : ℕ) : MGraph :=
  let s := vertices p.2 i
  ⟨s,(edgesOfInput p.1).filter fun e =>
    s.contains e.1 && s.contains e.2 && (row (packing p.2) e.1).contains e.2⟩

theorem room_time : ComputableInPolyTime (fun z : Layout.Input × ℕ => room z.1 z.2)
    (encPair Layout.EI encUnary) encMGraph := by
  have hg := (fst Layout.EI encUnary).fst'
  have hd := (fst Layout.EI encUnary).snd'
  have hs := row_time (fibers_time.comp hd) (snd _ _)
  have ha := packing_time.comp hd
  unfold room vertices
  apply GraphicTSP.Matching.mk' hs
  unfold Layout.EI encInstance
  fun_prop

theorem vertex_spec (h : Recorded d C) (k : C.Piece) :
    Trim.Valid n (vertices d (name d C k)) ∧ elems n (vertices d (name d C k)) = fiber k := by
  obtain ⟨v,hv,he⟩ := name_vertex h k
  unfold vertices
  rw [← hv]
  refine ⟨?_,show marks n (fibers d) v = _ from (fiber_codes h v).trans (congrArg fiber he)⟩
  rw [fiber_eq h]
  exact (valid_range _).sub List.filter_sublist

theorem in_room (h : Recorded d C) (k : C.Piece) (i j : Fin n) :
    (i.val,j.val) ∈ (room (graphInput G,d) (name d C k)).edges ↔
    i < j ∧ i ∈ fiber k ∧ j ∈ fiber k ∧ C.packing.Adj i j := by
  have he (v : Fin n) : v.val ∈ vertices d (name d C k) ↔ v ∈ fiber k := by
    rw [← (vertex_spec h k).2,mem_elems]
  simp only [room,List.mem_filter,edge_iff,Bool.and_eq_true,List.contains_iff_mem,
    (packing_codes h).2,he]
  exact ⟨fun ⟨⟨hl,_⟩,⟨hi,hj⟩,hm⟩ => ⟨hl,hi,hj,hm⟩,
    fun ⟨hl,hi,hj,hm⟩ => ⟨⟨hl,C.packing_host hm⟩,⟨hi,hj⟩,hm⟩⟩

theorem room_inside (h : Recorded d C) (k : C.Piece) :
    Inside G (fiber k) (room (graphInput G,d) (name d C k)) := by
  obtain ⟨hv,hs⟩ := vertex_spec h k
  refine ⟨⟨hv.1,?_⟩,hv.2,hs,?_⟩
  · intro e he
    obtain ⟨i,j,hl,_,rfl⟩ := (mem_edgesOfInput_graphInput _).mp (List.mem_filter.mp he).1
    obtain ⟨_,hi,hj,_⟩ := (in_room h k i j).mp he
    exact ⟨mem_elems.mp (hs.symm ▸ hi),mem_elems.mp (hs.symm ▸ hj),(Fin.lt_def.mp hl).ne⟩
  intro i j he
  exact (edge_iff _ _).mp (List.mem_filter.mp he).1 |>.2

theorem ascending (h : Recorded d C) (k : C.Piece)
    (e : (room (graphInput G,d) (name d C k)).Edge) :
    (room_inside h k).a e < (room_inside h k).b e :=
  ((in_room h k _ _).mp ((room (graphInput G,d) (name d C k)).edges.get_mem e)).1

end Poly.Weave
