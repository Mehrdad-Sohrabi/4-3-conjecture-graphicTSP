import Poly.RedRunDualRows
import Poly.RedRunClosed

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots Gap.Ear.Wiring

variable {T : Fin n → Finset X.Wire}

theorem red_dual_pair (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k)
    (hs : (activeVertices X k).card = 2) (ht : GateAt X T k)
    (hp : ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i)
    (he : (X.outs k).card ≤ 2) :
    RedCoreEarns d X w v l k (limit r k) := by
  obtain ⟨a,b,hh⟩ := two_active_vertices hs
  have hc := (ring_shape ha ho).1
  have hs' := red_state (v:=v) h hw hm hz ht hp (by omega) hh
  obtain ⟨h₆,h₄⟩ := red_pair_prices (P:=P) hm hv he
  by_cases hx : C.Exceptional k
  · have hsize : Fintype.card ↥(fiber k) = 4 := by
      rw [Fintype.card_coe]
      exact (quartet (C.exceptional_cycle hx).1).1
    have hb := X.internal_connected k (nonplain_ring k hc.1)
    exact red_unlocked_rows h hw hm hv hz hs' hh hc (unlocked_four hb hsize hh.1)
      (h₄ fun h₀ => by have := C.exceptional_allowance hx; omega)
  by_cases hf : X.EffectiveCorners k
  · by_cases hb : TwinBarrier (C:=C) k a b
    · have hi : RedSupplied (Contraction.inside k) a b := by
        intro m f A hA
        exact RedTwin.supplied hc.1 hx hf hh hb f hA
      exact (red_wide_state h hw hm hv hz hs' hh hi h₆).final.core
    have ho' := down hm.1 hm.2.1
    have hu : v ∉ fiber k → X.Outlet k :=
      fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
    have hl := leaf_pair h hw ho' hu hz hh.1 hs' (ring_run_supply hc.1 hx hf hh hb)
    exact (RedEarns.mono (redStation_include hl) h₆).core
  obtain ⟨⟨c,hc'⟩,hu⟩ := red_closed_alternative hm ha ho he hx hf
  have hprice := h₄ (fun h₁ h₂ => red_held ht (hu h₁ h₂) hp)
  by_cases hl : LockedSites (Contraction.inside k) a b
  · exact red_core_state h hw hm hv hz hs' hh (red_one_supplied hc.1 hx hc' hh hl) hprice
  exact red_unlocked_rows h hw hm hv hz hs' hh hc hl hprice

theorem red_dual_small (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) (hp : RingDual X k P)
    (hs : (activeVertices X k).card ≤ 2) :
    RedCoreEarns d X w v l k (limit r k) := by
  rcases hp with ⟨hi,hg⟩|⟨hh,T,ht,hp⟩|⟨hn,hh,_⟩
  · exact (red_inactive_gate h hw hm hv hz ha ho hi hg).core
  · by_cases he : (X.outs k).card ≤ 2
    · exact red_dual_pair h hw hm hv hz ha ho hh ht hp he
    have hk : k ≠ r := by rintro rfl; simp [hm.1] at he
    have ht' := (hm.2.2.2.2 k hk ho).resolve_left (fun h => he h.1.2.2.1)
    exact (red_triple_rows h hw hm hv hz ho ⟨red_protected_count ht',hh⟩ ht hp).core
  have := active_count_ne_one X k
  have h₁ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  omega

end Poly.Layout.Physical
