import Poly.WeaveActualState

/-! # Interior criteria for the installed weak and strict pair algorithms -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel Poly.Weave.Hybrid Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
    {v : Fin n} {a b : ↥(fiber k)}
open Gap.Slots Gap.Shore

/-- Thinness may occur at either end, independently of which gate is read. -/
def ThinPair (k : C.Piece) (a b : ↥(fiber k)) :=
  (neigh (Contraction.inside k) a).card = 2 ∨ (neigh (Contraction.inside k) b).card = 2

def NoSplit (k : C.Piece) (a b : ↥(fiber k)) :=
  ¬ ∃ S T, Adaptive.Rich (Contraction.inside k) S ∧ Adaptive.Rich (Contraction.inside k) T ∧
    Disjoint S T ∧ a ∉ S ∧ a ∉ T ∧ b ∉ S ∧ b ∉ T

/-- Each alternative is a hypothesis only about the packing, the wiring
and the two vertices. In particular a marked subgraph only certifies a
structural condition and is never part of the input to the machine. -/
def StrictInterior (X : Wiring C.packing G) (k : C.Piece) (a b : ↥(fiber k)) : Prop :=
  Unlock.Seam.Prepared (Contraction.inside k) a b ∨
  (∃ T F, Adaptive.Marked (Contraction.inside k) a b T F) ∨
  (C.RingMember k ∧ ¬ C.Exceptional k ∧ X.EffectiveCorners k ∧
    (ThinPair (C:=C) k a b ∨ NoSplit (C:=C) k a b))

def PairDue (X : Wiring C.packing G) (r k : C.Piece) :=
  ∃ a b, TwoSites X k a b ∧
    ((ThinPair (C:=C) k a b ∧ demand X r k ≤ C.allowance k + 2) ∨
     (StrictInterior X k a b ∧ demand X r k ≤ C.allowance k + 3))

theorem StrictInterior.accepted (ht : StrictInterior X k a b) (hs : TwoSites X k a b) :
    Unlock.Bud.Supplied (Contraction.inside k) a b ∨
    Unlock.Bud.Supplied (Contraction.inside k) b a := by
  rcases ht with ht|⟨T,F,ht⟩|⟨hr,hex,ha,ht⟩
  · exact .inl (Unlock.Bud.supplied (Unlock.Seam.prepared ht))
  · exact .inl (Unlock.Bud.supplied (Unlock.Seam.marked ht))
  have hx (z : ↥(fiber k)) (hh : Source.Inner a b z) : ¬ X.Active k z.val :=
    hs.2.1 _ z.property (Subtype.val_injective.ne hh.1) (Subtype.val_injective.ne hh.2)
  rcases ht with (ht|ht)|ht
  · exact .inl (Unlock.Bud.supplied (Unlock.Seam.quiet X hr hex ha hs.1 ht hx))
  · exact .inr (Unlock.Bud.supplied
      (Unlock.Seam.quiet X hr hex ha hs.1.symm ht (fun z hh => hx z ⟨hh.2,hh.1⟩)))
  exact .inl ((Unlock.Bud.quiet_or_disjoint X hr hex ha hs.1 hx).resolve_right ht)

theorem ThinPair.bridgeless (ht : ThinPair (C:=C) k a b) :
    ConnectedOn (Contraction.inside k) univ 2 := by
  have hu : 3 ≤ Fintype.card ↥(fiber k) := by
    obtain ⟨i,hi⟩ : ∃ i, (neigh (Contraction.inside k) i).card = 2 :=
      Or.elim ht (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    have hh := card_lt_univ_of_notMem (s:=neigh (Contraction.inside k) i) (x:=i) (by simp)
    rw [hi] at hh
    exact hh
  have hc := member_twoConnected C.subcubic k
  exact Source.base (hc.connected hu) (hc.bridgeless hu)

end Poly.Layout.Physical
