import Poly.Family
import GraphicTSP.Found.PolyTime.Enum

/-! # Transporting a tour through deletion of edges

The spanning subgraph is supplied by its edge indices. Since the solver
is total even on malformed inputs, only the witness needs any
structural properties.
-/
namespace Poly.Block.Family
open GraphicTSP GraphicTSP.MGraph GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

def write (H : MGraph) (s l : List ℕ) :=
  (List.range H.edges.length).map fun i =>
    if s.contains i then l.getD (s.idxOf i) 0 else 0

variable {H : MGraph} {s l : List ℕ}

theorem sub_simple (hh : H.IsSimple) (hs : s.Sublist (List.range H.edges.length)) :
    (H.sub H.verts s).IsSimple := by
  have h : (List.range H.edges.length).map H.endsN = H.edges := by
    refine List.ext_getElem (by simp) ?_
    intro i h1 h2
    rw [List.getElem_map,List.getElem_range,MGraph.endsN,List.getD_eq_getElem _ _ h2]
  have he : (H.sub H.verts s).edges.Sublist H.edges := (hs.map H.endsN).trans
    (by rw [h])
  exact ⟨⟨hh.1.1,fun p hp => hh.1.2 _ (he.subset hp)⟩,hh.2.sublist (he.map _)⟩

theorem write_ok (hs : s.Sublist (List.range H.edges.length))
    (ht : (H.sub H.verts s).IsTour ((H.sub H.verts s).mult l)) :
    H.IsTour (H.mult (write H s l)) ∧ (write H s l).sum ≤ l.sum := by
  let J := H.sub H.verts s
  have hn : s.Nodup := List.nodup_range.sublist hs
  have hv : ∀ i ∈ s, i < H.edges.length := fun _ hi => List.mem_range.mp (hs.subset hi)
  let f := H.subEdge H.verts s hv
  have hf (i : J.Edge) : H.ends (f i) = J.ends i := (sub_ends_eq hv i).symm
  have hi (i : J.Edge) : s.idxOf (f i).val = i.val :=
    List.get_idxOf hn ⟨i.val,by have := i.isLt; simpa [J] using this⟩
  have hin : Function.Injective f := by
    intro i j he
    apply Fin.ext
    rw [← hi i,he,hi]
  have hread (e : H.Edge) : H.mult (write H s l) e =
      if e.val ∈ s then l.getD (s.idxOf e.val) 0 else 0 := by
    rw [mult,write,List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_range]
    simp only [List.contains_iff_mem]
  have hit (i : J.Edge) : H.mult (write H s l) (f i) = J.mult l i := by
    have hb : (f i).val ∈ s := List.getElem_mem _
    rw [hread,ite_eq_left hb,hi]
    rfl
  have miss : ∀ e ∉ Set.range f, H.mult (write H s l) e = 0 := by
    intro e he
    have hne : e.val ∉ s := by
      intro hm
      have hi' := List.idxOf_lt_length_iff.mpr hm
      apply he
      refine ⟨⟨s.idxOf e.val,by simpa [J] using hi'⟩,Fin.ext ?_⟩
      exact List.getElem_idxOf hi'
    rw [hread,ite_eq_right hne]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv'
    have he : J.degOf (J.mult l) v = H.degOf (H.mult (write H s l)) v := by
      unfold degOf
      refine Fintype.sum_of_injective f hin _ _ (fun e he => by simp [miss e he]) ?_
      intro i
      rw [hit]
      simp only [Incident,hf]
    rw [← he]
    exact ht.1 v hv'
  · intro x hx y hy
    exact Linked.map_edges f hf (fun i hi' => by rw [hit];exact hi') (ht.2 x hx y hy)
  have hsz : J.size (J.mult l) = H.size (H.mult (write H s l)) :=
    Fintype.sum_of_injective f hin _ _ miss (fun i => (hit i).symm)
  have he : List.ofFn (H.mult (write H s l)) = write H s l := by
    refine List.ext_getElem (by simp [write]) fun i _ h₂ => ?_
    rw [List.getElem_ofFn]
    simp [MGraph.mult,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂]
  rw [← he,List.sum_ofFn]
  exact hsz.ge.trans (MGraph.size_mult_le _)

/-- Run the cubic solver on a specified spanning subgraph. -/
def onEdges (p : MGraph × List ℕ) :=
  write p.1 p.2 (Cubic.best (p.1.sub p.1.verts p.2))

theorem onEdges_time : ComputableInPolyTime onEdges
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  have h : ComputableInPolyTime (fun p : MGraph × List ℕ => p.1.sub p.1.verts p.2)
      (encPair encMGraph (encList encUnary)) encMGraph := by
    unfold MGraph.sub
    simp only [show ∀ (G : MGraph) (i : ℕ), G.edges.getD i (0,0) = G.endsN i from fun _ _ => rfl]
    polytime
  have ht := Cubic.best_time.comp h
  have hw : ComputableInPolyTime (fun p : (MGraph × List ℕ) × List ℕ => write p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph (encList encUnary)) (encList encUnary)) (encList encUnary) := by
    unfold write
    polytime
  exact hw.comp (id'.prod ht)

theorem onEdges_ok (hh : H.IsSimple) (hs : s.Sublist (List.range H.edges.length))
    (hn : 4 ≤ H.card) (hc : (H.sub H.verts s).IsCubic)
    (hb : (H.sub H.verts s).IsBridgeless) :
    H.IsTour (H.mult (onEdges (H,s))) ∧ 3*(onEdges (H,s)).sum + 4 ≤ 4*H.card := by
  have h := sub_simple hh hs
  have hk : Cut.Kernel (H.sub H.verts s) :=
    ⟨h.1,hc,Cut.from_bridgeless hb,show 2 ≤ H.card by omega⟩
  obtain ⟨ht,hsize⟩ := Cubic.estimate hk hb.1 (Cut.simple_credit hk h hn)
  have hw := write_ok hs ht
  exact ⟨hw.1,(Nat.add_le_add_right (Nat.mul_le_mul_left 3 hw.2) 4).trans hsize⟩

end Poly.Block.Family

