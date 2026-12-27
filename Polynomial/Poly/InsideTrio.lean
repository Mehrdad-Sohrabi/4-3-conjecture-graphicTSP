import Poly.InsideState
import Poly.CycleRunOnly

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

theorem internal_trio (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ord : C.Ordinary k) {z : ℝ} (hs : Mandate.ThreeSite X k z) :
    InnerEarns d X w v l k z := by
  obtain ⟨W,hW,hc⟩ := hs
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  obtain ⟨a,b,c,s,hab,hac,hbc,ht,hp⟩ := three_inputs h hw ho hz hi W hW v
  rcases hc with hc|⟨hx,h₃,hc⟩
  · have hx := CycleRun.trio_invoice h hw ho he hz ord hab hac hbc s ht hp
    apply InnerEarns.mono hx
    unfold toll
    unfold Wiring.base Mandate.exitFee at hc
    split <;> linarith
  exact InnerEarns.mono (CycleRun.trio_invoice_only h hw ho he hz ord hab hac hbc s ht hp hx h₃) hc

theorem trio_base (hs : Mandate.ThreeSite X k (Mandate.rate X k)) :
    Mandate.ThreeSite X k (Wiring.base k) := by
  have hb : Mandate.rate X k ≤ Wiring.base k + 1 := by
    unfold Mandate.rate; split_ifs <;> linarith
  obtain ⟨W,hW,hc⟩ := hs
  refine ⟨W,hW,?_⟩
  rcases hc with hc|⟨ho,h₃,_⟩
  · left
    unfold Mandate.exitFee at hc ⊢
    have hin : (X.outs k).card ≤ 2 := by
      by_contra! hn
      have hh : (3:ℝ) ≤ ((X.outs k).card:ℝ) := by exact_mod_cast hn
      linarith
    have h2 : ((X.outs k).card:ℝ) ≤ 2 := by exact_mod_cast hin
    linarith
  exact .inr ⟨ho,h₃,le_rfl⟩

end Poly.Layout.Physical
