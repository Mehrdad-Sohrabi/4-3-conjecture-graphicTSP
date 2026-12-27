import Poly.WeaveTrials

/-! # Adding terminal choices one piece at a time -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Unlock.Register
variable {I : Type} [Fintype I] {weight : I → ℝ} {u v : Station} {r : I → Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ} {fee : ℝ}

theorem Earns.enlarge (hh : Earns G S base h r weight u fee)
    (hg : u.1.1 = v.1.1) (he : u.2.1 = v.2.1) (ht : tables u ⊆ tables v) :
    Earns G S base h r weight v fee := by
  obtain ⟨q,hq,hc⟩ := hh
  refine ⟨q,?_,hc⟩
  intro i
  obtain ⟨t,hm,hf,hl⟩ := hq i
  refine ⟨t,?_,?_,hl⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨x,ht hx,by simp only [pay,hg,he]⟩
  simpa only [offer,hg] using hf

theorem installed {s : List ℕ} {a b c : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : (a,b,c) ∈ trials s :=
  List.mem_flatMap.mpr ⟨_,ha,List.mem_flatMap.mpr ⟨_,hb,List.mem_map.mpr ⟨_,hc,rfl⟩⟩⟩

def Available (f : Answer) :=
  f = Unlock.Seam.whole ∨ f = Unlock.Basic.weak ∨ f = Unlock.Bud.solve

theorem Earns.registered_by {p : Layout.Input} {w : Solution} {i : ℕ} {t : Trio}
    {f : Answer} (hf : Available f)
    (ht : t ∈ trials (vertices p.2 i))
    (hv : Earns G S base h r weight (prepBy f p w i t) fee) :
    Earns G S base h r weight (station p w i) fee := by
  refine hv.enlarge rfl rfl ?_
  intro x hx
  have hs : x ∈ groupBy f p w i := List.mem_flatMap.mpr ⟨t,ht,hx⟩
  have hm : x ∈ (station p w i).2.2 := by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    change x ∈ groupBy Unlock.Seam.whole p w i ++ groupBy Unlock.Basic.weak p w i ++ groupBy Unlock.Bud.solve p w i
    rw [List.mem_append,List.mem_append]
    rcases hf with rfl|rfl|rfl
    · exact .inl (.inl hs)
    · exact .inl (.inr hs)
    exact .inr hs
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))

theorem Earns.registered {p : Layout.Input} {w : Solution} {i : ℕ} {t : Trio}
    (ht : t ∈ trials (vertices p.2 i))
    (hv : Earns G S base h r weight (prep p w i t) fee) :
    Earns G S base h r weight (station p w i) fee :=
  hv.registered_by (Or.inl rfl) ht

theorem Earns.registered_pair {a b : ↥(fiber k)} (hd : Recorded d C)
    (hv : Earns G (fiber k) base h r weight
      (prep (graphInput G,d) w (name d C k) (a.val.val,b.val.val,a.val.val)) fee) :
    Earns G (fiber k) base h r weight (station (graphInput G,d) w (name d C k)) fee :=
  hv.registered (installed ((mem_cell hd k _).mpr (mem_fiber.mp a.property))
    ((mem_cell hd k _).mpr (mem_fiber.mp b.property))
    ((mem_cell hd k _).mpr (mem_fiber.mp a.property)))

theorem Earns.registered_choice {a b : ↥(fiber k)} (hd : Recorded d C)
    {f : Answer} (hf : Available f)
    (hv : Earns G (fiber k) base h r weight
      (prepBy f (graphInput G,d) w (name d C k) (a.val.val,b.val.val,a.val.val)) fee) :
    Earns G (fiber k) base h r weight (station (graphInput G,d) w (name d C k)) fee :=
  hv.registered_by hf (installed ((mem_cell hd k _).mpr (mem_fiber.mp a.property))
    ((mem_cell hd k _).mpr (mem_fiber.mp b.property))
    ((mem_cell hd k _).mpr (mem_fiber.mp a.property)))

end Poly.Weave
