import Poly.CenterRunShape

/-! # Residual geometry on a two-exit ordinary center -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Gap.Circle.Stem Gap.Missing Gap.Links Gap.Cover Gap.Ear.Wiring
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)} {z : ℝ}

open Gap.Source.Patch

theorem center_row_hit (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ord : C.Ordinary k) (hp : CenterPair X k a b)
    (hh : ∀ i, ∃ e ∈ X.outs k, (encoding h hw).row l i e = true) :
    InnerEarns d X w v l k (base k) := by
  apply InnerEarns.mono (pair_no_reserve h hw hm hz hi hk hp.1.isolated
    (Mandate.ordinary_degree ord _) hh)
  rw [hp.2.1]
  push_cast
  linarith

theorem center_row_strict (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hp : CenterPair X k a b)
    (hs : EitherWay (C:=C) k a b) :
    InnerEarns d X w v l k (base k) := by
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  have ha := hp.1.isolated
  have hv := pair_state (v:=v) h hw ho hz ha.1 ha.2.2 (inside_signal ha.2.1 (hi _ a.property))
  have hc : 4 * ((fiber k).card : ℝ) - 6 + toll X P v k ≤ base k := by
    unfold toll base
    rw [hp.2.1]
    split <;> push_cast <;> linarith
  rcases hs with hs|hs
  · exact InnerEarns.mono (leaf_pair h hw ho he hz ha.1 hv hs) hc
  exact InnerEarns.mono (leaf_pair h hw ho he hz ha.1.symm (reverse_state hv) hs) hc

theorem center_one_cut (hop : (X.outs k).card = 2) (hn : (Entering X k).card = 1) :
    ThreeExitCut X k := by
  have heq : crossing X.a X.b (fiber k) = X.outs k ∪ Entering X k := by
    ext e
    simp only [crossing,Entering,Wiring.outs,Missing.outgoing,mem_union,mem_filter,mem_univ,true_and]
    tauto
  have hdj : Disjoint (X.outs k) (Entering X k) := disjoint_left.mpr
    fun _ he hf => (mem_filter.mp he).2.2 (mem_filter.mp hf).2.1
  refine ⟨fiber k,?_,?_⟩
  · rw [heq,card_union_of_disjoint hdj,hop,hn]
  rw [heq]
  exact subset_union_left

end Poly.Layout.Physical
