import Poly.RingRunShape

/-! # Costs for nonordinary members from graph hypotheses only -/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)}

def RingOffer (X : Wiring C.packing G) (r k : C.Piece) :=
  ∃ a b, ActivePair X k a b ∧ Unlock.Bud.Supplied (Contraction.inside k) a b ∧
    (k = r ∨ (X.outs k).card ≤ C.allowance k + 2)

def RingBarrier (X : Wiring C.packing G) (r k : C.Piece) :=
  Mandate.Critical C k ∧
  ((k = r ∧ Mandate.ShortSource X k ∧ C.fixedSites k = ∅) ∨
   (k ≠ r ∧ X.Admissible k ∧ Mandate.Short X k)) ∧
  (activeVertices X k = ∅ ∨ 3 ≤ (activeVertices X k).card ∨
    (∃ a b, ActivePair X k a b ∧
      ((k ≠ r ∧ X.ProtectedTriple k ∧ C.allowance k = 0 ∧ (X.outs k).card = 3) ∨
       C.Exceptional k ∨ ClosedGate X k ∨
       (X.EffectiveCorners k ∧ TwinBarrier (C:=C) k a b))))

theorem ring_branch (hm : Normal X r) (ha : Mandate.Remaining X r k)
    (ho : ¬ C.Ordinary k) : RingOffer X r k ∨ RingBarrier X r k := by
  obtain ⟨hc,he⟩ := ring_shape ha ho
  apply or_iff_not_imp_left.mpr
  intro hs
  refine ⟨hc,he,?_⟩
  have hn := active_count_ne_one X k
  by_cases h0 : activeVertices X k = ∅
  · exact .inl h0
  right
  by_cases h3 : 3 ≤ (activeVertices X k).card
  · exact .inl h3
  have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  obtain ⟨a,b,hp⟩ := two_active_vertices (X:=X) (k:=k) (by omega)
  refine .inr ⟨a,b,hp,?_⟩
  by_cases he : k = r ∨ (X.outs k).card ≤ C.allowance k + 2
  case neg => exact .inl (ring_exit_cost hm ho he)
  right
  by_cases hx : C.Exceptional k
  · exact .inl hx
  right
  rcases effective_or_closed hm k with hf|hf
  · exact .inr ⟨hf,by_contra fun ht => hs ⟨a,b,hp,ring_run_supply hc.1 hx hf hp ht,he⟩⟩
  exact .inl hf

end Poly.Layout.Physical
