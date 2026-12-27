import Poly.CriticalRunRoot

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


theorem protected_block (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (r : C.Piece)
    (hr : Leaves d C (layout (job d C r)) r r) (hs : ShortRings C r)
    (hp : ∀ X : Wiring C.packing G, Written d C X (layout (job d C r)) → Normal X r →
      (activeVertices X r).card = 2 ∧
        (∀ k, k ≠ r → Leaves d C (layout (job d C r)) r k →
          InternalDue X r k ∨ TripleDebt X r k) ∧
        ((univ.filter (Leaves d C (layout (job d C r)) r)).filter (TripleDebt X r)).card ≤ 1) :
    Transfers.InBudget C d := by
  by_contra hf
  obtain ⟨X,hw,hm,hb,hi,_⟩ := blocked_at hf r
  obtain ⟨ha,hd,hc⟩ := hp X hw hm
  obtain ⟨Y,hy,_,_,_,_,_,_,ht⟩ := Mandate.outcome h hg hn r
  have he := written_unique hw hy
  subst Y
  have hh := ht r hr
  have ho := short_root_offer hm hh ha hs
  refine hi (protected_pool_root hm hr ho ?_ hc)
  intro k hk
  by_cases he : k = r
  · subst k
    exact .inl (ho.due hm)
  exact hd k he hk

theorem blocked_shortfall (hf : ¬ Transfers.InBudget C d) (r : C.Piece) :
    let w := layout (job d C r)
    ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
      ((∃ k, Leaves d C w r k ∧ ¬ InternalDue X r k ∧ ¬ TripleDebt X r k) ∨
        ((univ.filter (Leaves d C w r)).filter (Backer X r)).card <
        ((univ.filter (Leaves d C w r)).filter (TripleDebt X r)).card) := by
  obtain ⟨X,hw,hm,_,hi,_⟩ := blocked_at hf r
  refine ⟨X,hw,hm,or_iff_not_imp_left.mpr ?_⟩
  intro hh
  push Not at hh
  exact lt_of_not_ge (fun h => hi (protected_pool hm
    (fun k hk => or_iff_not_imp_left.mpr (hh k hk)) h))

end Poly.Layout.Physical
