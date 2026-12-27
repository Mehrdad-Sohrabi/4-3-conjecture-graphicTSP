import Poly.ArcHostBase

/-! # The full host station preserves every earned price, for arbitrary old tables -/
namespace Poly.ArcHost
open Poly.Weave Poly.Trim Poly.Block Poly.Unlock Poly.Unlock.Register GraphicTSP GraphicTSP.Input
open Poly.Layout Poly.Layout.Physical Poly.Layout.Dispatch
open Gap Gap.Contraction Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {d : Record} {C : Cover G}
  {k : C.Piece} {u v : Station} {base : Fin n} {h : Fin n → ℕ}
  {I : Type} [Fintype I] {weight : I → ℝ} {r : I → Common} {fee : ℝ}

lemma in_tables {u : Station} {x : List ℕ} (hx : x ∈ u.2.2) : x ∈ tables u :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))

theorem expand (z : Inside G S u.1.1) (y : Inside G S v.1.1) (hy : Full y G)
    (hv : u.1.1.verts = v.1.1.verts) (hp : u.2.1 = v.2.1)
    (ht : copied n v.1.1 u ⊆ v.2.2)
    (he : Earns G S base h r weight u fee) :
    Earns G S base h r weight v fee := by
  obtain ⟨q,hq,hc⟩ := he
  refine ⟨q,?_,hc⟩
  intro i
  obtain ⟨t,hm,hf,hl⟩ := hq i
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  let w := carry n u.1.1 v.1.1 x
  have hw : w ∈ tables v := in_tables (ht (List.mem_map.mpr ⟨x,hx,rfl⟩))
  have hm' : tourMatrix n (extend n v.1.1 w (Weave.pay (r i) v)) =
      tourMatrix n (extend n u.1.1 x (Weave.pay (r i) u)) := by
    funext a b
    rw [extended,extended,show tourMatrix n (put n v.1.1 w) = _ from carry_read z y hy x]
    simp only [Weave.pay,hv,hp]
  refine ⟨_,List.mem_map.mpr ⟨w,hw,rfl⟩,?_,?_⟩
  · rw [hm']
    simpa only [offer,hv] using hf
  rwa [hm']

theorem lift (hd : Recorded d C) (hu : u.1.1 = room (graphInput G,d) (name d C k))
    (he : Earns G (fiber k) base h r weight u fee) :
    Earns G (fiber k) base h r weight (augment (graphInput G,d) (name d C k) u) fee := by
  have hz : Inside G (fiber k) u.1.1 := hu.symm ▸ room_inside hd k
  refine expand hz (fullRoom_inside hd k) (fullRoom_full hd k)
    (by rw [hu];rfl) rfl ?_ he
  intro x hx
  change x ∈ copied (order d) _ u ++ _
  rw [order_eq hd]
  exact List.mem_append.mpr (.inl hx)

end Poly.ArcHost
