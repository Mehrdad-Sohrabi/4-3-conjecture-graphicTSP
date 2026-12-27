import Poly.RedRunOptions
import Poly.RedManyMenu
import Poly.UnlockPatchesDraw
import Poly.UnlockRegister
import Gap.RingMeasure

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

def zone (S : Finset ↥(fiber k)) := S.image Subtype.val

theorem in_zone (v : ↥(fiber k)) : v.val ∈ zone S ↔ v ∈ S := by simp [zone]

theorem zone_sub (S : Finset ↥(fiber k)) : zone S ⊆ fiber k := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact a.property

def liftZone (i : ↥S) : ↥(zone S) := ⟨i.val.val,(in_zone i.val).mpr i.property⟩

noncomputable def zoneEquiv (S : Finset ↥(fiber k)) : ↥S ≃ ↥(zone S) :=
  Equiv.ofBijective liftZone (by
    constructor
    · intro x y he
      exact Subtype.ext (Subtype.ext (congrArg (fun v : ↥(zone S) => v.val) he))
    intro x
    obtain ⟨a,ha,he⟩ := mem_image.mp x.property
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩)

theorem in_zone_wire (X : Wiring C.packing G) {a : ↥(fiber k)} {x : ↥S}
    (ha : a ∉ S) (hx : (Contraction.inside k).Adj a x.val) :
    ∃ i, serial X i = sorted a.val.val x.val.val.val ∧
      i ∈ Accounts.crosses X.a X.b (fiber k) (zone S) ∧ OuterSite X.a X.b (zone S) i x.val.val := by
  have hh : (Contraction.core C.packing).Adj a.val x.val.val :=
    Contraction.internal.mpr ⟨hx,
      (mem_fiber.mp a.property).trans (mem_fiber.mp x.val.property).symm⟩
  obtain ⟨i,hi⟩ := X.kept hh
  refine ⟨i,?_⟩
  change (X.a i = a.val ∧ X.b i = x.val.val) ∨ (X.a i = x.val.val ∧ X.b i = a.val) at hi
  rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    simp [serial,OuterSite,Accounts.crosses,h₁,h₂,mem_fiber.mp a.property,mem_fiber.mp x.val.property,in_zone,ha,x.property,
      sorted_comm a.val.val x.val.val.val]

theorem zone_cut (X : Wiring C.packing G) {x y : ↥(zone S)} {i j : X.Wire}
    (hs : Shore.d (Contraction.inside k) S = 2) (hne : x ≠ y)
    (hi : i ∈ Accounts.crosses X.a X.b (fiber k) (zone S)) (hx : OuterSite X.a X.b (zone S) i x.val)
    (hj : j ∈ Accounts.crosses X.a X.b (fiber k) (zone S)) (hy : OuterSite X.a X.b (zone S) j y.val) :
    i ≠ j ∧ Accounts.crosses X.a X.b (fiber k) (zone S) = {i,j} := by
  have hne' := Subtype.val_injective.ne hne
  have h : i ≠ j := by
    have hm := x.property
    have hn := y.property
    unfold OuterSite at hx hy
    grind
  have hc : (Accounts.crosses X.a X.b (fiber k) (zone S)).card = 2 :=
    (X.cut_measure k (Subset.refl _) S).symm.trans hs
  exact ⟨h,(eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [hc,card_pair h])).symm⟩

end Poly.Layout.Physical.Remote
