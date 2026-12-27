import Poly.PruneBridgeDelta

/-! # The cut and degree checks use the original vertex numbers -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Slots
open Poly.Layout Dispatch Trim Poly.Layout.Physical Poly.Weave Poly.Block Poly.Block.Matrix
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

theorem sub_degree (h : Recorded d C) (k : C.Piece) (s : Trio) (x : ↥(fiber k)) :
    (cut3 (room (graphInput G,d) (name d C k)) s).deg x.val.val =
      (neigh (subGraph d C k s) x).card := by
  rw [← Cut.delta_singleton (sub_inside h k s).wf,← Shore.singleton]
  apply sub_delta h k s
  intro y
  rw [mem_singleton,mem_singleton,Subtype.ext_iff,Fin.ext_iff]

theorem sub_strong (h : Recorded d C) (k : C.Piece) (s : Trio) :
    Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2 ↔
      Shore.ConnectedOn (subGraph d C k s) univ 2 := by
  let J := cut3 (room (graphInput G,d) (name d C k)) s
  let z := sub_inside h k s
  have hv (x : ↥(fiber k)) : x.val.val ∈ J.verts :=
    mem_elems.mp (show x.val ∈ elems n J.verts by rw [z.sites];exact x.property)
  constructor
  · intro hc A x _ hx y _ hy
    let q : ↥(fiber k) ↪ ℕ := ⟨fun i => i.val.val,fun _ _ e => Subtype.ext (Fin.ext e)⟩
    let U := A.map q
    have ha (x : ↥(fiber k)) : x ∈ A ↔ x.val.val ∈ U :=
      (show q x ∈ A.map q ↔ x ∈ A from mem_map' _).symm
    rw [← sub_delta h k s ha]
    apply hc
    refine ⟨?_,⟨_,(ha x).mp hx⟩,_,hv y,mt (ha y).mpr hy⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact List.mem_toFinset.mpr (hv j)
  rintro hc U ⟨hu,⟨x,hx⟩,y,hy,hy'⟩
  let A : Finset ↥(fiber k) := univ.filter (fun i => i.val.val ∈ U)
  have ha (x : ↥(fiber k)) : x ∈ A ↔ x.val.val ∈ U := by simp [A]
  have read (i : ℕ) (hi : i ∈ J.verts) : ∃ j : ↥(fiber k), j.val.val = i :=
    ⟨⟨⟨i,z.bound _ hi⟩,z.contains _ hi⟩,rfl⟩
  obtain ⟨a,rfl⟩ := read x (List.mem_toFinset.mp (hu hx))
  obtain ⟨b,rfl⟩ := read y hy
  rw [sub_delta h k s ha]
  exact hc A a (mem_univ _) ((ha _).mpr hx) b (mem_univ _) (mt (ha _).mp hy')

end Poly.Layout.Physical.Remote
