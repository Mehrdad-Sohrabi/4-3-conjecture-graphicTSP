import Poly.RedRunInactive
import Poly.RedRunRows

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Outer.Direct Gap.Ear.Wiring

theorem red_can_hold (hm : Normal X r) (ha : Mandate.Remaining X r k)
    (ho : ¬ C.Ordinary k) (hs : activeVertices X k = ∅)
    (he : (X.outs k).card = 2) : CanHold X k := by
  obtain ⟨ht,t,hk,hh⟩ := (red_inactive_shape hm ha ho hs).2.2.2 he
  refine ⟨t,hk,X.outs k,he,?_,X.together_safe hh ht hk⟩
  intro e he
  have hd := (down hm.1 hm.2.1 k) e (mem_filter.mp he).2.1 (mem_filter.mp he).2.2
  exact mem_filter.mpr ⟨mem_univ _,hh.2 e he, (hh.2 e he) ▸ hd⟩

theorem red_inactive_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) (hs : activeVertices X k = ∅)
    (hp : (X.outs k).card = 2 → Held X P k) :
    RedEarns d X w v l k (limit r k) := by
  obtain ⟨hr,h₀,he,_⟩ := red_inactive_shape hm ha ho hs
  obtain ⟨a,b,ha',hh⟩ := red_inactive_supply hm hr h₀ hs
  apply RedEarns.mono (red_closed_rows h hw hm hv hz hs ha' hh)
  rw [toll,limit,h₀,base]
  by_cases hk : k = r
  · subst k
    simp [hm.1,mem_fiber.mpr hv]
  rw [ite_eq_right hk]
  by_cases he' : (X.outs k).card = 2
  · simp [hp he',he']
    linarith
  have hz : ((X.outs k).card : ℝ) ≤ 1 := by exact_mod_cast (show (X.outs k).card ≤ 1 by omega)
  split <;> push_cast <;> linarith

theorem red_inactive_gate (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) (hs : activeVertices X k = ∅)
    (hp : GateAt X P k) : RedEarns d X w v l k (limit r k) :=
  red_inactive_rows h hw hm hv hz ha ho hs
    (fun he => hp.held.mpr (red_can_hold hm ha ho hs he))

theorem red_inactive_root (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (ha : Mandate.Remaining X r r) (hs : activeVertices X r = ∅) :
    RedEarns d X w v l r (limit r r) := by
  have ho : ¬C.Ordinary r := by
    intro hh
    obtain ⟨_,_,hc,_⟩ := ha.resolve_right (by rintro (h|h) <;> exact h.1 rfl)
    exact hc.2.1 (Cover.Installed.closed_circle X hh)
  exact red_inactive_rows h hw hm hv hz ha ho hs (by simp [hm.1])

end Poly.Layout.Physical
