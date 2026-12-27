import Poly.CenterRunPrice
import Poly.CenterRunColor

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
/-- A failed two-exit center has nonadjacent active endpoints despite a
short arc or a crossing chord, and both exits evade every three-edge cut.
On even cycles there must be a spanning open tour at the exact weak bound. -/
def CenterObstacle (X : Wiring C.packing G) (k : C.Piece) :=
  ∃ a b, CenterPair X k a b ∧ ¬ (Contraction.inside k).Adj a b ∧
    ¬ EitherWay (C:=C) k a b ∧ ¬ ThreeExitCut X k ∧ (Entering X k).card ≠ 1 ∧
    (Even (fiber k).card →
      ∃ u, OpenTour (Contraction.inside k) a b u ∧
        2 * Gap.length u + 4 = 3 * ((fiber k).card : ℝ))

theorem center_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ht : Leaves d C w r k) (ord : C.Ordinary k)
    (e f : ↥X.labels) (heq : X.outs k = {.inr e,.inr f})
    (hp : X.PairAt C.coordinates k e f)
    (hn : ¬ CenterObstacle X k) : InnerEarns d X w v l k (base k) := by
  obtain ⟨a,b,hs⟩ := center_pair h hw hm hk ht ord e f heq hp
  by_contra hbad
  apply hn
  have hstrict : ¬ EitherWay (C:=C) k a b :=
    fun hc => hbad (center_row_strict h hw hm hk hz hi hs hc)
  have hcut : ¬ ThreeExitCut X k := fun hc =>
    hbad (center_row_hit h hw hm hk hz hi ord hs (cut_hits h hw hz hs.2.1.ge hc))
  refine ⟨a,b,hs,fun ha => hstrict (.inl (Unlock.Bud.supplied (cycle_service X ord ha))),
    hstrict,hcut,fun hc => hcut (center_one_cut hs.2.1 hc),?_⟩
  intro he
  by_contra! hmiss
  have hm' : PairRun.Misses (Contraction.inside k) a b := by
    intro u hu
    rw [Fintype.card_coe]
    exact hmiss u hu
  apply hbad
  apply InnerEarns.mono (two_credit (m:=6) h hw hm hk hz hi ord hs.1.isolated
    (.inr (.inr ⟨rfl,hm',by rwa [Fintype.card_coe]⟩)))
  norm_num [Mandate.exitFee,hs.2.1]

/-- On every bipartition of an even member, an unpaid center has the
same endpoint color for order divisible by four, and distinct colors
for order two modulo four. -/
theorem CenterObstacle.colors (hc : CenterObstacle X k) (he : Even (fiber k).card) :
    ∃ a b, CenterPair X k a b ∧ ¬ (Contraction.inside k).Adj a b ∧
      ∀ S, PairRun.Coloring (Contraction.inside k) S → a ∉ S →
        (b ∈ S ↔ ¬ Even ((fiber k).card / 2)) := by
  obtain ⟨a,b,hp,hne,_,_,_,ht⟩ := hc
  obtain ⟨u,hu,hl⟩ := ht he
  refine ⟨a,b,hp,hne,?_⟩
  intro S hs ha
  have hneq : ¬(b ∈ S ↔ Even ((fiber k).card / 2)) := by
    intro hh
    apply PairRun.color_misses hs ha (b:=b) (by rwa [Fintype.card_coe]) u hu
    rwa [Fintype.card_coe]
  tauto

theorem two_colored (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ord : C.Ordinary k) (hp : IsolatedSites X k a b)
    (he : Even (fiber k).card) {S : Finset ↥(fiber k)}
    (hs : PairRun.Coloring (Contraction.inside k) S)
    (ha : a ∉ S) (hb : b ∈ S ↔ Even ((fiber k).card / 2)) :
    InnerEarns d X w v l k (base k - 6 + Mandate.exitFee X k) := by
  have hc := PairRun.color_misses hs ha (b:=b) (by rwa [Fintype.card_coe])
  simpa using two_credit (v:=v) (m:=6) h hw hm hk hz hi ord hp
    (.inr (.inr ⟨rfl,hc,by rwa [Fintype.card_coe]⟩))

end Poly.Layout.Physical
