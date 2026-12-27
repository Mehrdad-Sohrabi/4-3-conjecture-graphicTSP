import Poly.RedManyCore
import Poly.RedManyTransfer
import Poly.RedManyState
import Poly.CycleRunBody

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


def ThreeTrim (d : Record) (X : Wiring C.packing G) (k : C.Piece) : Prop :=
  let H := room (graphInput G,d) (name d C k)
  ∃ s ∈ skips3 H, let J := cut3 H s
                  Cut.Strong J 2 ∧ (∀ i ∈ J.verts, J.deg i ≤ 3) ∧
                  (∀ i ∈ activeVertices X k, J.deg i.val = 2)

private theorem cut_trio {S : Finset (Fin n)}
    {level : Fin n → ℕ} {I : Type} [Fintype I] {rs : I → Common}
    {wt : I → ℝ} {z : ℝ} {u : Station} {s : Trio} {Y : Finset ℕ}
    (hu : ∀ i, Permitted G S v level (rs i) u)
    (hn : ∑ i, wt i = 1)
    (hc : (cut3 u.1.1 s).IsConnected)
    (hj : Cut.Kernel (trioKernel ((cut3 u.1.1 s,u.1.2),u.2.1,[])))
    (hb : Cut.Block (trioKernel ((cut3 u.1.1 s,u.1.2),u.2.1,[])) Y)
    (q : I → Fin 3)
    (ht : ∀ j, (∑ i, if q i = j then wt i else 0) = 1 / 3)
    (hp : ∀ i, ∀ y ∈ S, Even (threeNeed u (q i) y.val + Weave.exitsAt (rs i).2.2 y.val))
    (hf : ∑ i, wt i * (3 * ((pay (rs i) u).length : ℝ)) ≤ z) :
    Earns G S v level rs wt ((cut3 u.1.1 s,u.1.2),u.2.1,[])
      (4 * (u.1.1.card : ℝ) - 6 + z) :=
  Earns.trio (u:=((cut3 u.1.1 s,u.1.2),u.2.1,[])) (r:=rs) (weight:=wt)
    (fun i => permitted3 (hu i) u.1.2 s) hn hc hj hb q ht hp hf

set_option maxHeartbeats 600000 in
theorem red_three_invoice (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i)
    (hs : (activeVertices X k).card = 3) (hh : ThreeTrim d X k) :
    RedEarns3 d X w v l k (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) := by
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun h =>
    hm.2.1 k (fun he => h (mem_fiber.mpr (hv.trans he.symm)))
  obtain ⟨a,b,c,z,ma,mb,mc,ab,ac,bc,ht,hp⟩ := many_three_inputs h hw ho hz hi hs v
  let t : Trio := (a.val,b.val,c.val)
  let H := room (graphInput G,d) (name d C k)
  obtain ⟨s,hsk,hb,hd,ha⟩ := hh
  let J := cut3 H s
  let u := install (graphInput G,d) w (name d C k) t
  have mem (i) (hi : i ∈ activeVertices X k) : i.val ∈ J.verts :=
    (mem_cell h k _).mpr (mem_fiber.mp (mem_filter.mp hi).1)
  have hi' : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed (mem _ ma) (mem _ mb) (mem _ mc)
  refine red_three_registered (X:=X) (k:=k) (s:=s) (t:=t) hi' hsk ?_
  obtain ⟨hu,hf⟩ := released h hw ho he hz t
  have hwf : J.WF := ⟨(room_inside h k).wf.1,
    fun e he => (room_inside h k).wf.2 e (List.mem_filter.mp he).1⟩
  have hc : J.IsConnected := hb.connected hwf (B:=∅) (by simp) (by simp)
  obtain ⟨hJ,hB⟩ := CycleRun.many_hub hwf hb hd (ha _ ma) (ha _ mb) (ha _ mc)
    (mem _ ma) (mem _ mb) (mem _ mc)
    (fun e => ab (Fin.ext e)) (fun e => ac (Fin.ext e)) (fun e => bc (Fin.ext e))
  have hcell : u.1.1.card = (fiber k).card := CycleRun.cell_size h k
  have hx := cut_trio (u:=u) (s:=s) (rs:=rowAt G d w v l) (wt:=weight l) (z:=toll X P v k)
    hu hz.accounts.prob hc hJ hB z ht hp hf
  rw [hcell] at hx
  exact hx

theorem red_three_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (_ha : Mandate.Remaining X r k) (_ho : ¬ C.circlePart k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i)
    (hs : (activeVertices X k).card = 3) (hh : ThreeTrim d X k)
    (hf : k = r ∨ (X.outs k).card ≤ C.allowance k + 2) :
    RedEarns3 d X w v l k (limit r k) := by
  obtain ⟨q,hq,hc⟩ := red_three_invoice h hw hm hv hz hi hs hh
  refine ⟨q,hq,hc.trans ?_⟩
  unfold limit Wiring.base toll
  by_cases he : k = r
  · subst k
    have hm' : v ∈ fiber r := mem_fiber.mpr hv
    simp [hm.1,hm']
    linarith [Nat.cast_nonneg (α:=ℝ) (C.allowance r)]
  have hn : ((X.outs k).card : ℝ) ≤ C.allowance k + 2 := by exact_mod_cast hf.resolve_left he
  rw [ite_eq_right he]
  split <;> linarith

end Poly.Layout.Physical
