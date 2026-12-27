import Poly.PruneBridgeChoice

/-! # Retaining all edges except those needed to expose two thin sites -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Slots
open Poly.Layout Dispatch Trim Poly.Layout.Physical Poly.Weave
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {k : C.Piece}

theorem thin_skip (h : Recorded d C) {x y : ↥(fiber k)} (ht : ThinBoth (Contraction.inside k) x y) :
    ∃ s ∈ skips3 (room (graphInput G,d) (name d C k)),
      Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2 ∧
      (neigh (subGraph d C k s) x).card = 2 ∧ (neigh (subGraph d C k s) y).card = 2 := by
  obtain ⟨J,hj,hc,hx,hy⟩ := ht
  let m := (room (graphInput G,d) (name d C k)).edges.length
  obtain ⟨i,hi,hi',hxi⟩ := Thin.choose h hj hx
  obtain ⟨j,hj',hj'',hyj⟩ := Thin.choose h hj hy
  let s := (i,j,m)
  have hle : J ≤ subGraph d C k s := by
    intro u v ha
    exact (Thin.retained h s (hj ha)).mpr
      ⟨hi' _ _ ha,hj'' _ _ ha,(List.idxOf_lt_length_of_mem (Thin.key_mem h (hj ha))).ne⟩
  refine ⟨s,Weave.installed (List.mem_range.mpr (Nat.lt_succ_of_le hi))
    (List.mem_range.mpr (Nat.lt_succ_of_le hj')) (List.mem_range.mpr (Nat.lt_succ_self m)),
    (sub_strong h k s).mpr ?_,?_,?_⟩
  · intro A a _ ha b _ hb
    apply (hc A a (mem_univ _) ha b (mem_univ _) hb).trans
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases he : J.Adj u v
    · simp [Shore.m,he,hle he]
    simp [Shore.m,he]
  · rw [← hx]
    congr 1
    ext v
    rw [mem_neigh,mem_neigh]
    refine ⟨fun ha => ?_,fun ha => hle ha⟩
    by_contra hv
    have hg := sub_le h k s ha
    exact ((Thin.retained h s hg).mp ha).1 (hxi v hg hv)
  rw [← hy]
  congr 1
  ext v
  rw [mem_neigh,mem_neigh]
  refine ⟨fun ha => ?_,fun ha => hle ha⟩
  by_contra hv
  have hg := sub_le h k s ha
  exact ((Thin.retained h s hg).mp ha).2.1 (hyj v hg hv)

end Poly.Layout.Physical.Remote
