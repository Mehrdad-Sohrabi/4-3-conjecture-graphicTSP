import Gap.JoinDualFinal
import Gap.SourceProtectedPre

/-! A protected pair at a thin vertex and an ordinary exit at a cubic vertex. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}
variable {Y D : Type} [DecidableEq Y] [Fintype D]
    {L : Exterior Y ↥(fiber k) D} {d e : D}

theorem protected_quote [Fintype Y] (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2)
    (dq : (neigh (inside k) q).card = 3) (hl : L.Linked p q) (hp : Exit L p e) (hq : Exit L q d)
    (he : ∀ v, Inner p q v → (L.Effective v ↔ X.Active k v.val)) :
    X.LocalPair k p q ∨ Estimate (inside k) L p q d e := by
  rcases X.protected_cases hr hex ha hne dp dq hl hp hq he with h|⟨S,hps,hqs,hz,hint⟩
  · exact h
  exact .inr (Estimate.dual_patch hz (ring_pair (C:=C) (nonplain_ring k hr))
    ((show Subcubic C.packing from C.subcubic).part (fiber k)) hps hqs hne hint hl hq hp)

end Gap.Ear.Wiring
