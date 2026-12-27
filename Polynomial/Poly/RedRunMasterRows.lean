import Poly.RedRunMaster
import Poly.RedRunOneShore
import Poly.RedTwinSingle
import Poly.RedTwinResult

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Unlock Poly.Outer.Direct

def RedCoreEarns (d : Record) (X : Wiring C.packing G) (w : Solution) (v : Fin n)
    (l : Coupling.Law (List Bool)) (k : C.Piece) (z : ℝ) :=
  Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
    (redCoreStation (((graphInput G,d),w),name d C k)) z

theorem RedFinalEarns.core {z : ℝ} (he : RedFinalEarns d X w v l k z) :
    RedCoreEarns d X w v l k z :=
  he.enlarge rfl rfl (tables_append _ _)

theorem RedCoreEarns.mono {z z' : ℝ} (he : RedCoreEarns d X w v l k z) (hz : z ≤ z') :
    RedCoreEarns d X w v l k z' := by
  obtain ⟨m,hm,hh⟩ := he
  exact ⟨m,hm,hh.trans hz⟩

theorem red_core_registered {z : ℝ} {t : Trio}
    (ht : t ∈ Weave.trials (vertices d (name d C k)))
    (he : Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
        (prepBy RedSingle.run (graphInput G,d) w (name d C k) t) z) :
    RedCoreEarns d X w v l k z := by
  refine he.enlarge rfl rfl ?_
  intro x hx
  have ht' : x ∈ redCoreExtra (graphInput G,d) w (name d C k) :=
    List.mem_flatMap.mpr ⟨t,ht,hx⟩
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr ht'))))))

open Gap.Shore Gap.Adaptive Gap.Slots


theorem RedEarns.core {z : ℝ} (hh : RedEarns d X w v l k z) :
    RedCoreEarns d X w v l k z := hh.weak.wide.final.core

theorem RedEarns3.core {z : ℝ} (hh : RedEarns3 d X w v l k z) :
    RedCoreEarns d X w v l k z := hh.final.core

theorem red_one_supplied (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (ht : ∀ i ∈ Wiring.corners C k, i ≠ c → (neigh (Contraction.inside k) i).card = 3)
    (ha : ActivePair X k a b) (hh : LockedSites (Contraction.inside k) a b) :
    RedOneSupplied (Contraction.inside k) a b := by
  intro m f A hA
  obtain ⟨S,hs,ht',hc,he⟩ := red_one_shore X hA hr hex ht hh
  have hb := X.internal_connected k (Wiring.nonplain_ring k hr)
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  exact RedSingle.supplied hA hb hd ha.1 hh.1 hs ht' hc he

theorem red_wide_state (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hp : PairState (C:=C) k d w v l a b) (ha : ActivePair X k a b)
    (hh : RedSupplied (Contraction.inside k) a b)
    (he : 4 * ((fiber k).card : ℝ) - 6 + toll X P v k ≤ limit r k) :
    RedWideEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  obtain ⟨s,hp,hq⟩ := hp
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := released h hw ho hx hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  have h₁ := Unlock.Register.red_wide_earns (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) hu (room_full h k) (packing_codes h)
    rfl rfl ha.1 hh hz.accounts.prob s hp hq hf
  exact (red_wide_registered ht h₁).mono he

theorem red_weak_state (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hp : PairState (C:=C) k d w v l a b) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k) (hd : (neigh (Contraction.inside k) a).card = 3)
    (hr : Removable (Contraction.inside k) a) (he : 4 * ((fiber k).card : ℝ) - 4 + toll X P v k ≤ limit r k) :
    RedWeakEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  obtain ⟨s,hp,hq⟩ := hp
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := released h hw ho hx hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  have hd' := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hm' := member_twoConnected C.subcubic k
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    exact Wiring.three k (Wiring.nonplain_ring k hc.1)
  have hb := Source.base (hm'.connected hn) (hm'.bridgeless hn)
  have h₁ := red_earns_weak (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) hu (room_full h k) (packing_codes h)
    rfl rfl ha.1 hb hd' hd hr hz.accounts.prob s hp hq hf
  exact (red_weak_registered ht h₁).mono he

theorem red_core_state (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hp : PairState (C:=C) k d w v l a b) (ha : ActivePair X k a b)
    (hh : RedOneSupplied (Contraction.inside k) a b)
    (he : 4 * ((fiber k).card : ℝ) - 4 + toll X P v k ≤ limit r k) :
    RedCoreEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  obtain ⟨s,hp,hq⟩ := hp
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := released h hw ho hx hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  have h₁ := Unlock.Register.red_core_earns (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) hu (room_full h k) (packing_codes h)
    rfl rfl ha.1 hh hz.accounts.prob s hp hq hf
  exact (red_core_registered ht h₁).mono he

end Poly.Layout.Physical
