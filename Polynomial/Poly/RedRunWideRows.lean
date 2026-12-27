import Poly.RedRunWide

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Unlock Poly.Outer.Direct

def RedWideEarns (d : Record) (X : Wiring C.packing G) (w : Solution) (v : Fin n)
    (l : Coupling.Law (List Bool)) (k : C.Piece) (z : ℝ) :=
  Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
    (redWideStation (graphInput G,d) w (name d C k)) z

theorem RedWeakEarns.wide {z : ℝ} (he : RedWeakEarns d X w v l k z) :
    RedWideEarns d X w v l k z :=
  he.enlarge rfl rfl (tables_append _ _)

theorem RedWideEarns.mono {z z' : ℝ} (he : RedWideEarns d X w v l k z) (hz : z ≤ z') :
    RedWideEarns d X w v l k z' := by
  obtain ⟨m,hm,hh⟩ := he
  exact ⟨m,hm,hh.trans hz⟩

theorem red_wide_registered {z : ℝ} {t : Trio}
    (ht : t ∈ Weave.trials (vertices d (name d C k)))
    (he : Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
        (prepBy RedTwin.run (graphInput G,d) w (name d C k) t) z) :
    RedWideEarns d X w v l k z := by
  refine he.enlarge rfl rfl ?_
  intro x hx
  have ht' : x ∈ redWideExtra (graphInput G,d) w (name d C k) :=
    List.mem_flatMap.mpr ⟨t,ht,hx⟩
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr ht'))))))

open Gap.Shore Gap.Adaptive Gap.Slots

theorem red_wide_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i) (ha : ActivePair X k a b)
    (hh : RedSupplied (Contraction.inside k) a b)
    (he : internalDemand X r k ≤ C.allowance k + 3) :
    RedWideEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  have hp := pair_state (v:=v) h hw ho hz ha.1 ha.2.2.2 (inside_signal ha.2.1 (hi _ a.property))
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
  apply RedWideEarns.mono (red_wide_registered ht h₁)
  have h₂ := internal_price (P:=P) (X:=X) (k:=k) hv 3
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr he
  rw [Nat.cast_add] at h₃
  unfold internalPrice at h₂
  push_cast at h₂ h₃
  linarith

end Poly.Layout.Physical
