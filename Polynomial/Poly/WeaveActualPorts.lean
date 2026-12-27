import Poly.WeaveActual

/-! # From two active sites to an observed marginal

The two sets of incident exterior wires are disjoint. With only outgoing
wires and at most five such wires one of the two sites has at most two
of them. Its parity is therefore observable from the computed recipe.
-/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel Poly.Weave.Hybrid Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
    {v : Fin n} {a b : ↥(fiber k)}

theorem boundary_out (hv : v ∈ fiber k) (ho : X.OnlyOut k)
    {e : X.Wire} (he : e ∈ boundaryAt X k v) :
    e ∈ X.outs k ∧ X.a e = v := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp he
  have hb : X.b e ∉ fiber k := fun hb => hn (mem_filter.mpr ⟨hi,ho e hb,hb⟩)
  have ha := (mem_filter.mp hi).2.resolve_right (fun h => hb (h.symm ▸ hv))
  exact ⟨mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hv,hb⟩,ha⟩

def ActivePair (X : Wiring C.packing G) (k : C.Piece) (a b : ↥(fiber k)) :=
  a ≠ b ∧ X.Active k a.val ∧ X.Active k b.val ∧
    ∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y

theorem ActivePair.sites (ha : ActivePair X k a b)
    (ho : X.OnlyOut k) (hd : X.Down k) (hs : (X.outs k).card ≤ 5) : TwoSites X k a b := by
  have ht : Disjoint (boundaryAt X k a.val) (boundaryAt X k b.val) := by
    apply disjoint_left.mpr
    intro e he hf
    exact ha.1 (Subtype.ext ((boundary_out a.property ho he).2.symm.trans (boundary_out b.property ho hf).2))
  have hh : boundaryAt X k a.val ∪ boundaryAt X k b.val ⊆ X.outs k := by
    intro e he
    rcases mem_union.mp he with he|he
    · exact (boundary_out a.property ho he).1
    exact (boundary_out b.property ho he).1
  have hz := (card_le_card hh).trans hs
  rw [card_union_of_disjoint ht] at hz
  refine ⟨ha.1,ha.2.2.2,?_⟩
  by_cases hx : (boundaryAt X k a.val).card ≤ 2
  · exact .inl (visible_top ha.2.1 a.property hx ho hd)
  exact .inr (visible_top ha.2.2.1 b.property (by omega) ho hd)

theorem ThreeExit (ho : X.OnlyOut k) (hd : X.Down k) (hl : (X.outs k).card ≤ 3)
    (ha : ActivePair X k a b) : TwoSites X k a b :=
  ha.sites ho hd (by omega)

theorem top_demand (hk : k ≠ r)
    (hs : (X.outs k).card ≤ 2 ∨ CanHold X k ∧ (X.outs k).card ≤ 3) :
    demand X r k ≤ C.allowance k + 3 := by
  unfold demand
  rcases hs with hs|⟨hh,hs⟩
  · rw [ite_eq_right hk]
    split <;> omega
  simp [hh,hk];omega

end Poly.Layout.Physical
