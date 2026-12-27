import Poly.WeaveActualInterior

/-! # Pricing the actual terminal rows under seam or degree conditions -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel Poly.Weave.Hybrid Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
    {v : Fin n} {a b : ↥(fiber k)}

variable {l : Coupling.Law (List Bool)}

theorem strict_rows (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hp : GateAt X P k) (hs : TwoSites X k a b) (ht : StrictInterior X k a b) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) := by
  have hm := hs.parity (v:=v) h hw ho hz hp
  rcases ht.accepted hs with ht|ht
  · exact leaf_pair h hw ho he hz hs.1 hm ht
  exact leaf_pair h hw ho he hz hs.1.symm (reverse_state hm) ht

theorem thin_rows (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hp : GateAt X P k) (hs : TwoSites X k a b) (ht : ThinPair (C:=C) k a b) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 4 + toll X P v k) := by
  have hm := hs.parity (v:=v) h hw ho hz hp
  have hb := ht.bridgeless
  have hc := (show Subcubic C.packing from C.subcubic).part (fiber k)
  rcases ht with ht|ht
  · exact weak_pair h hw ho he hz hs.1 hm hb hc ht
  exact weak_pair h hw ho he hz hs.1.symm (reverse_state hm) hb hc ht

def PairLevel (X : Wiring C.packing G) (k : C.Piece) (m : ℕ) :=
  ∃ a b, TwoSites X k a b ∧
    ((m = 2 ∧ ThinPair (C:=C) k a b) ∨ (m = 3 ∧ StrictInterior X k a b))

theorem PairDue.level (hd : PairDue X r k) :
    ∃ m, PairLevel X k m ∧ demand X r k ≤ C.allowance k + m := by
  rcases hd with ⟨a,b,hs,⟨ht,hm⟩|⟨ht,hm⟩⟩
  · exact ⟨2,⟨a,b,hs,.inl ⟨rfl,ht⟩⟩,hm⟩
  exact ⟨3,⟨a,b,hs,.inr ⟨rfl,ht⟩⟩,hm⟩

theorem level_rows (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hp : GateAt X P k) {m : ℕ} (hd : PairLevel X k m) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 2 * (m:ℝ) + toll X P v k) := by
  rcases hd with ⟨a,b,hs,⟨rfl,ht⟩|⟨rfl,ht⟩⟩
  · rw [show 2 * ((2:ℕ):ℝ) = 4 from by norm_num]
    exact thin_rows h hw ho he hz hp hs ht
  rw [show 2 * ((3:ℕ):ℝ) = 6 from by norm_num]
  exact strict_rows h hw ho he hz hp hs ht

end Poly.Layout.Physical
