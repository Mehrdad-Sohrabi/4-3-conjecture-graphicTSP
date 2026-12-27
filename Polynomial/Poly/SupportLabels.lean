import Poly.SupportMachine
import Poly.SupportAtoms

/-! # The filtered list enumerates the positive LP coordinates exactly -/

namespace Poly.Support
open GraphicTSP Gap Finset Face.Raw
variable {n : ℕ} {G : SimpleGraph (Fin n)} {H : MGraph} {Q : Grid}

def first (hw : H.WF) (hv : H.verts = List.range n) (e : H.Edge) : Fin n :=
  ⟨(H.ends e).1,List.mem_range.mp (hv ▸ hw.fst_mem e)⟩

def second (hw : H.WF) (hv : H.verts = List.range n) (e : H.Edge) : Fin n :=
  ⟨(H.ends e).2,List.mem_range.mp (hv ▸ hw.snd_mem e)⟩

theorem simple_retain (hs : H.IsSimple) (Q : Grid) : (retain H Q).IsSimple := by
  have hsub : (retain H Q).edges.Sublist H.edges := List.filter_sublist
  exact ⟨⟨hs.1.1,fun _ hp => hs.1.2 _ (hsub.subset hp)⟩,hs.2.sublist (hsub.map _)⟩

theorem positive_iff (Q : Grid) (i j : Fin n) :
    positive Q (i.val,j.val) ↔ 0 < Trim.readGrid n Q i j := by
  rw [← Trim.entry_eq]
  simp [positive]

theorem enumerate (hx : Feasible G (Trim.readGrid n Q))
    (hw : H.WF) (hv : H.verts = List.range n) (he : H = retain (ofSimpleGraph G) Q) :
    Enumerates (Trim.readGrid n Q) (first hw hv) (second hw hv) := by
  have hpos (e : H.Edge) : H.ends e ∈ (ofSimpleGraph G).edges ∧ positive Q (H.ends e) := by
    have hh := H.ends_mem e
    have hid : H.edges = (ofSimpleGraph G).edges.filter (positive Q) := congrArg MGraph.edges he
    exact List.mem_filter.mp (hid ▸ hh)
  have hlt (e : H.Edge) : first hw hv e < second hw hv e := by
    obtain ⟨i,j,h,_,hp⟩ := (mem_edges_ofSimpleGraph G).mp (hpos e).1
    change (H.ends e).1 < (H.ends e).2
    rw [hp]
    exact h
  refine ⟨fun e => (positive_iff _ _ _).mp (hpos e).2,?_,?_⟩
  · intro e f hef
    rcases hef with ⟨ha,hb⟩|⟨ha,hb⟩
    · have hsub : H.edges.Sublist (ofSimpleGraph G).edges := by rw [he];exact List.filter_sublist
      apply ((nodup_edges_ofSimpleGraph (G:=G)).sublist hsub).get_inj_iff.mp
      exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
    have hh := hlt e
    rw [ha,hb] at hh
    exact ((hlt f).asymm hh).elim
  have key (i j : Fin n) (hij : i < j) (hp : 0 < Trim.readGrid n Q i j) :
      ∃ e, first hw hv e = i ∧ second hw hv e = j := by
    have hg : G.Adj i j := by_contra fun hn => hp.ne' (hx.supp _ _ hn)
    have hi : (i.val,j.val) ∈ H.edges := by
      rw [he]
      exact List.mem_filter.mpr ⟨(mem_edges_ofSimpleGraph G).mpr ⟨i,j,hij,hg,rfl⟩,
        (positive_iff _ _ _).mpr hp⟩
    obtain ⟨e,he'⟩ := List.mem_iff_get.mp hi
    exact ⟨e,Fin.ext (congrArg Prod.fst he'),Fin.ext (congrArg Prod.snd he')⟩
  intro i j hp
  have hij : G.Adj i j := by_contra fun hn => hp.ne' (hx.supp _ _ hn)
  rcases lt_or_gt_of_ne hij.ne with h|h
  · obtain ⟨e,he⟩ := key i j h hp
    exact ⟨e,Or.inl he⟩
  obtain ⟨e,he⟩ := key j i h (by rwa [hx.symm j i])
  exact ⟨e,Or.inr he⟩

end Poly.Support
