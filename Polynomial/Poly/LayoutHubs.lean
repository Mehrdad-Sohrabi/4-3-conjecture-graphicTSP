import Poly.LayoutGroups

/-! # Deterministic deepest centers and anchor endpoints -/
namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical

variable {V : Type} [Fintype V] {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}

namespace Carved
variable (h : Carved I vs A G w T D) [Nontrivial (T.KeptV D)] (hg : TwoConnected G)
include h hg

theorem select (site : V → V → K) (x : T.Remote D) :
    ∃ (v : T.KeptV D) (z : V), z ∈ (T.pieces D G site).off (T.group D G x) ∧
      G.Adj v.val z ∧
      (∀ y, (T.pieces D G site).touches (T.group D G x) y →
        height w (I y.val) ≤ height w (I v.val)) ∧
      centerAt A vs w (I x.val) = (I v.val,I z) := by
  obtain ⟨a,ha⟩ := (T.pieces D G site).touches_somewhere hg (T.group D G x)
  obtain ⟨hx,hmax⟩ := deepest_spec w ⟨_,(h.touch_iff site x a).mpr ha⟩
  obtain ⟨v,hv⟩ := (h.trunk.names _).mp (List.mem_filter.mp hx).1
  have hh : (T.pieces D G site).touches (T.group D G x) v :=
    (h.touch_iff site x v).mp (hv.symm ▸ hx)
  obtain ⟨z,hz⟩ := hh
  have he := head_witness 0 ⟨_,(h.anchor_iff site x v z).mpr hz⟩
  obtain ⟨b,hb⟩ := (h.deleted.names _).mp (List.mem_filter.mp he).1
  obtain ⟨hi,hadj⟩ := (h.anchor_iff site x v b.val).mp (hb.symm ▸ he)
  refine ⟨v,b.val,hi,hadj,?_,?_⟩
  · intro y hy
    rw [show I v.val = _ from hv]
    exact hmax _ ((h.touch_iff site x y).mpr hy)
  unfold centerAt
  dsimp only
  rw [← show I v.val = _ from hv]
  exact Prod.ext rfl hb.symm

theorem build (site : V → V → K) :
    ∃ H : (T.pieces D G site).Centers h.trunk.regrade,
      ∀ x : T.Remote D, centerAt A vs w (I x.val) =
        (I (H.hub (T.group D G x)).val,I (H.anchor (T.group D G x))) := by
  let P := T.pieces D G site
  have opt (i : T.Group D G) :
      ∃ (v : T.KeptV D) (z : V), z ∈ P.off i ∧ G.Adj v.val z ∧
        (∀ y, P.touches i y → height w (I y.val) ≤ height w (I v.val)) ∧
        ∀ x : T.Remote D, T.group D G x = i → centerAt A vs w (I x.val) = (I v.val,I z) := by
    obtain ⟨u,hu,rfl⟩ := P.inhabited i
    let x : T.Remote D := ⟨u,hu⟩
    obtain ⟨v,z,hi,ha,hd,he⟩ := h.select hg site x
    exact ⟨v,z,hi,ha,hd,fun y hh => (h.congr y x hh).trans he⟩
  choose hub foot hi ha hd he using opt
  exact ⟨⟨hub,foot,hi,ha,hd⟩,fun x => he _ x rfl⟩

end Carved
end Poly.Layout
