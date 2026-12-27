import Poly.PivotRunHit
import Poly.PivotRunCut

/-! # Pivots on an arbitrary labelled cut of size three

No adjacency or distance condition on the exit sites is needed. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Gap.Labelled Gap.Accounts Gap.Ear.Wiring Gap.Source.Patch
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)}

def ThreeExitCut (X : Wiring C.packing G) (k : C.Piece) :=
  ∃ Z, (crossing X.a X.b Z).card = 3 ∧ X.outs k ⊆ crossing X.a X.b Z

theorem cut_hits (h : Recorded d C) (hw : Written d C X w)
    (hz : Outer.Bundled (encoding h hw) P l) (hs : 2 ≤ (X.outs k).card)
    (ht : ThreeExitCut X k) (i : Idx l) :
    ∃ e ∈ X.outs k, (encoding h hw).row l i e = true := by
  let B := (encoding h hw).row l
  have ha : Accounts.Law X.a X.b (weight l) B :=
    (order_independent X).symm.law hz.accounts
  obtain ⟨Z,hZ,hc⟩ := ht
  let A := (crossing X.a X.b Z).filter (fun e => B i e)
  have ht : A.card = 2 :=
    crossing_saturated (fun e => (X.physical e).ne) ha hz.positive Z hZ i
  by_contra! hn
  have hh : Disjoint (X.outs k) A := disjoint_left.mpr fun e he hf =>
    by have := (mem_filter.mp hf).2; simp [B,hn e he] at this
  have hu := card_le_card (union_subset hc (show A ⊆ crossing X.a X.b Z from filter_subset _ _))
  rw [card_union_of_disjoint hh,ht,hZ] at hu
  omega

theorem pivot_cut (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hk : k ≠ r) (ho : C.Ordinary k) (L : X.Pivot k) (ht : ThreeExitCut X k) :
    InnerEarns d X w v l k (base k) :=
  pivot_hit h hw hm hz hi hk ho L (cut_hits h hw hz L.size.ge ht)

noncomputable def Entering (X : Wiring C.packing G) (k : C.Piece) :=
  Finset.univ.filter fun e => X.b e ∈ fiber k ∧ X.a e ∉ fiber k

theorem cut_of_single (L : X.Pivot k) (hn : (Entering X k).card ≤ 1) :
    ThreeExitCut X k := by
  obtain ⟨_,d,_,hd,_⟩ := L.through
  have hh : (Sum.inr d : X.Wire) ∈ Entering X k := by
    refine mem_filter.mpr ⟨mem_univ _,mem_fiber.mpr hd,?_⟩
    intro he
    exact X.unequal d ((mem_fiber.mp he).trans hd.symm)
  have hpos := card_pos.mpr (show (Entering X k).Nonempty from ⟨_,hh⟩)
  have heq : crossing X.a X.b (fiber k) = X.outs k ∪ Entering X k := by
    ext e
    simp only [crossing,Entering,Wiring.outs,Missing.outgoing,mem_union,mem_filter,mem_univ,true_and]
    tauto
  have hdj : Disjoint (X.outs k) (Entering X k) := disjoint_left.mpr
    fun _ he hf => (mem_filter.mp he).2.2 (mem_filter.mp hf).2.1
  refine ⟨fiber k,?_,?_⟩
  · rw [heq,card_union_of_disjoint hdj,L.size]
    omega
  rw [heq]
  exact subset_union_left

theorem pivot_single (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hk : k ≠ r) (ho : C.Ordinary k) (L : X.Pivot k) (hn : (Entering X k).card ≤ 1) :
    InnerEarns d X w v l k (base k) :=
  pivot_cut h hw hm hz hi hk ho L (cut_of_single L hn)

end Poly.Layout.Physical
