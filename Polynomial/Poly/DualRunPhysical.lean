import Poly.DualRunEligible
import Poly.DualRunBypass
import Poly.DualRunSpec
import Poly.DualRunRegion
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
open Gap.Source Gap.Slots Gap.Links Gap.Circle.Stem
open Gap.Labelled
variable {p q c : ↥(fiber k)} {s : Trio}

theorem shape_pins (hu : ExitShape X r k p q)
    (hq : (Missing.ports X.a X.b (fiber k) q.val).card = 1) (hk : k ≠ r) :
    (∃ e ∈ X.outs k, X.a e = p.val) ∧ (∃ e ∈ X.outs k, X.a e = q.val) := by
  have get (i : ↥(fiber k)) (hi : Missing.ports X.a X.b (fiber k) i.val ≠ ∅) :
      ∃ e ∈ X.outs k, X.a e = i.val := by
    obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hi
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,ha.symm ▸ i.property,hb⟩,ha⟩
  exact ⟨get p (mt hu.endOk.mpr hk),get q (by rw [ne_eq,←card_eq_zero,hq];decide)⟩

theorem live_endpoints (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) (s : Trio) :
    let D := localDrop (job d C r) w (name d C k) s
    let a := fun e : Kept h hw D => X.a e.val
    let b := fun e : Kept h hw D => X.b e.val
    (∀ i j : ↥(fiber k), (subGraph d C k s).Adj i j ↔ ∃ e, Touch a b i.val e j.val) ∧
    ∀ (i j : ↥(fiber k)) (e f), Touch a b i.val e j.val → Touch a b i.val f j.val → e = f := by
  intro D a b
  constructor
  · intro i j
    rw [sub_live h hw r k s i j]
    constructor
    · rintro ⟨e,he,hh⟩
      exact ⟨⟨e,he⟩,hh.imp id And.symm⟩
    rintro ⟨e,he⟩
    exact ⟨_,e.property,he.imp id And.symm⟩
  intro i j e f he hf
  have hi := i.property
  have hj := j.property
  unfold Touch a b at he hf
  exact Subtype.ext (X.unique_inner k (by grind) (by grind) (by grind) (by grind) (by grind))

theorem live_effective (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) (s : Trio)
    (x : ↥(fiber k)) (mask : X.Wire → Bool)
    (hb : Missing.Bypass (fun e : Kept h hw (localDrop (job d C r) w (name d C k) s) => X.a e.val)
       (fun e => X.b e.val) (fiber k))
    (hm : ∀ d ∈ Missing.inner X.a X.b (fiber k) x.val, ∀ f ∈ Missing.inner X.a X.b (fiber k) x.val,
      mask d = mask f)
    (he : (neigh (subGraph d C k s) x).Nonempty) (hs : Safe X.a X.b x.val mask) :
    let D := localDrop (job d C r) w (name d C k) s
    Safe (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val) x.val (fun e => mask e.val) := by
  intro D
  refine retained_by (fun e => (X.physical e).ne) x.property ?_ hb hm ?_ hs
  · intro e hh
    obtain ⟨ha,hb⟩ := localDrop_inside h hw (not_not.mp hh)
    exact ⟨mem_fiber.mpr ha,mem_fiber.mpr hb⟩
  rw [←card_pos,sub_inner h hw r k s x]
  exact card_pos.mpr he

end Poly.Layout.Physical.Remote
