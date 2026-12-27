import Gap.JoinDualCut
import Gap.AdaptiveDualOrder

/-! # The last connected-interior case with one quiet shore -/
noncomputable section
namespace Gap.Source
open Finset Slots Labelled
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p q : V}
    {L : Exterior X V D} {d e : D} {Z F : Finset V}

theorem Estimate.dual_patch (h : Quiet G L.Effective Z)
    (pair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ F, ∃ k ∈ F, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hd : Subcubic G) (hp : p ∉ Z) (hq : q ∉ Z) (hne : p ≠ q) (hi : Interior G p q)
    (hl : L.Linked p q) (_ha : Exit L q d) (_he : Exit L p e) :
    Estimate G L p q d e := by
  obtain ⟨H,hh,E,fe,A,B,f,c,hc,ho,hinj⟩ := h.dual_order pair hd hp hq hne hi
  obtain ⟨x,y,u,v,hxy,hu,hv,hx,hy,hs⟩ := h.terms
  intro Y F' fy dy ff l r z t h₁ h₂ h₃
  exact ho.allocated hh hc hp hq hl d hinj h.shore.size hxy hu hv hx hy hs e h.inactive
    l r z t h₁ h₂ h₃

end Gap.Source
