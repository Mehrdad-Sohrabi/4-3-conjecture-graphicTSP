import Gap.SourceColdCase
import Gap.AdaptiveUnique

/-! Reduction for a protected pair at one thin vertex and an ordinary
exit at a cubic vertex. A remaining quiet shore forces connected interior. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}
variable {Y D : Type} [DecidableEq Y] [Fintype D]
    {L : Exterior Y ↥(fiber k) D} {d e : D}

theorem protected_cases [Fintype Y] (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2)
    (dq : (neigh (inside k) q).card = 3) (hl : L.Linked p q) (hp : Exit L p e) (hq : Exit L q d)
    (he : ∀ v, Inner p q v → (L.Effective v ↔ X.Active k v.val)) :
    (X.LocalPair k p q ∨ Estimate (inside k) L p q d e) ∨
    ∃ S, p ∉ S ∧ q ∉ S ∧ Quiet (inside k) L.Effective S ∧ Interior (inside k) p q := by
  by_cases hoff : ∃ v, Inner p q v ∧ L.Effective v
  · rcases X.obstacle_or_quote hr hex ha hne dq hl hp hq he hoff with h|h
    · by_cases hlocal : X.LocalPair k p q
      · exact .inl (.inl hlocal)
      obtain ⟨S,hps,hqs,hz,_⟩ := h.core
      right
      refine ⟨S,hps,hqs,hz,?_⟩
      have hs := (show Subcubic C.packing from C.subcubic).part (fiber k)
      exact unique_interior hz.shore.base hs hne dp dq (ring_pair (C:=C) (nonplain_ring k hr))
        (X.export_active ha hne hl he) h.fixed h.high (fun h' => hlocal (X.local_pair hr he h h'))
    exact .inl (.inr h)
  push Not at hoff
  exact .inl (.inr (Estimate.strict hne hl (X.terminal_strict hr hex ha hne dp
    (fun i hi h => hoff i hi ((he i hi).mpr h))) hoff d e))

end Gap.Ear.Wiring
