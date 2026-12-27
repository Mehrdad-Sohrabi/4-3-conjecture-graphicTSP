import Poly.RedRunMenu
import Poly.RedRunRead

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Unlock Poly.Outer.Direct

def RedEarns (d : Record) (X : Wiring C.packing G) (w : Solution) (v : Fin n)
    (l : Coupling.Law (List Bool)) (k : C.Piece) (z : ℝ) :=
  Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
    (redStation (graphInput G,d) w (name d C k)) z

theorem InnerEarns.red {z : ℝ} (he : InnerEarns d X w v l k z) :
    RedEarns d X w v l k z := redStation_include he

theorem RedEarns.mono {z z' : ℝ} (he : RedEarns d X w v l k z) (hz : z ≤ z') :
    RedEarns d X w v l k z' := by
  obtain ⟨m,hm,hh⟩ := he
  exact ⟨m,hm,hh.trans hz⟩

theorem red_registered {z : ℝ} {t : Trio}
    (ht : t ∈ Weave.trials (vertices d (name d C k)))
    (he : Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
        (prepBy redPair (graphInput G,d) w (name d C k) t) z) :
    RedEarns d X w v l k z := by
  refine he.enlarge rfl rfl ?_
  intro x hx
  have ht' : x ∈ redExtra (graphInput G,d) w (name d C k) :=
    List.mem_flatMap.mpr ⟨t,ht,hx⟩
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr ht'))))))

theorem red_closed_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hs : activeVertices X k = ∅) (ha : (Contraction.inside k).Adj a b)
    (hh : Bud.Supplied (Contraction.inside k) a b) :
    RedEarns d X w v l k (4 * ((fiber k).card : ℝ) - 4 + toll X P v k) := by
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  have he : v ∉ fiber k → X.Outlet k := fun h =>
    hm.2.1 k (fun he => h (mem_fiber.mpr (hv.trans he.symm)))
  have ho := down hm.1 hm.2.1
  obtain ⟨hu,hf⟩ := released h hw ho he hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  apply red_registered ht
  refine red_earns (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) (packing_codes h) rfl rfl ha hh
    (room_full h k) hu hz.accounts.prob ?_ hf
  let B := (encoding h hw).row l
  have hb : Accounts.Law X.a X.b (weight l) B := (order_independent X).symm.law hz.accounts
  intro i y hy
  have hx : Tracks X (fun e => B i (.inr e)) (rowAt G d w v l i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have h₁ := hx.marked (B:=B i) (fun _ => rfl) y hy (hb.even i y)
  apply (Nat.even_add.mp h₁).mp
  apply X.quiet (B i) (hb.even i)
  intro hv ha
  have hh : y ∈ activeVertices X k := mem_filter.mpr ⟨hy,ha⟩
  simp [hs] at hh

end Poly.Layout.Physical
