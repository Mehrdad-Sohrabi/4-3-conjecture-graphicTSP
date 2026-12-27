import Poly.WeaveQuiet
import Poly.UnlockCubic

/-! # A verified terminal price or a pair of disjoint rich shores -/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts

variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {v : Fin n}
  {a b : ↥(fiber k)}

theorem strict_or_disjoint (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (hn : a ≠ b)
    (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (ha : X.EffectiveCorners k)
    (hq : ∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y)
    (hp : Signal X P k a.val) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) ∨
      ∃ S T, Adaptive.Rich (Contraction.inside k) S ∧ Adaptive.Rich (Contraction.inside k) T ∧
        Disjoint S T ∧ a ∉ S ∧ a ∉ T ∧ b ∉ S ∧ b ∉ T := by
  refine (Unlock.Bud.quiet_or_disjoint X hr hex ha hn (fun z h₁ =>
    hq z.val z.property (Subtype.val_injective.ne h₁.1) (Subtype.val_injective.ne h₁.2))).imp_left ?_
  exact leaf_pair h hw ho he hz hn (pair_state h hw ho hz hn hq hp)

theorem standard_pair (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (hn : a ≠ b)
    (hd : (X.insideAt k a.val).card = 2)
    (hq : ∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y)
    (hp : Signal X P k a.val) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 4 + toll X P v k) := by
  have h₂ : (Slots.neigh (Contraction.inside k) a).card = 2 := by
    rw [member_degree,← X.inner_card k _ a.property,hd]
  have hc := member_twoConnected C.subcubic k
  have hu : 3 ≤ Fintype.card ↥(fiber k) := by
    have hh := card_lt_univ_of_notMem (s:=Slots.neigh (Contraction.inside k) a) (x:=a) (by simp)
    rw [h₂] at hh
    exact hh
  exact weak_pair h hw ho he hz hn (pair_state h hw ho hz hn hq hp)
    (Source.base (hc.connected hu) (hc.bridgeless hu))
    ((show Subcubic C.packing from C.subcubic).part _) h₂

end Poly.Weave.Hybrid
