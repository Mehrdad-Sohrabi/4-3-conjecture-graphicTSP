import Poly.EarPaySolver

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

namespace ArmPay

def FailsAt (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    EarPay.Balanced X ({r} : Finset C.Piece)ᶜ ∧
    ∃ k, Leaves d C w r k ∧ Mandate.Remaining X r k ∧ Obstacle X r k

theorem failure (hf : ¬ Paid C d) (r : C.Piece) : FailsAt d C r := by
  by_contra hh
  apply hf
  refine ⟨r,?_⟩
  intro j w l h X hw hm hb v hv Q hz k hl ha hi
  by_contra hn
  exact hh ⟨X,hw,hm,hb,k,hl,ha,classified h hw hm hv hz hi hl ha hb hn⟩

/-- Each residual member needs a critical ring or two nonadjacent
exits for which no three-edge cut can enforce the choice of an exit. -/
def Difficult (X : Wiring C.packing G) (r k : C.Piece) :=
  (k ≠ r ∧ C.Ordinary k ∧ (X.outs k).card = 2 ∧
      ¬ ThreeExitCut X k ∧ (Entering X k).card ≠ 1 ∧
      ∃ a b, ActivePair X k a b ∧ ¬ (Contraction.inside k).Adj a b) ∨
  (¬ C.Ordinary k ∧ RingBarrier X r k ∧ ¬ InternalDue X r k ∧
    (k = r → (activeVertices X k).card = 2 → ¬ ShortRings C k))

theorem difficult (hh : Obstacle X r k) (hm : Normal X r) : Difficult X r k := by
  rcases hh with ⟨hl,⟨hk,ho,_,hc,hb⟩|⟨ho,hb,_,he⟩⟩
  · left
    refine ⟨hk,ho,hc,?_⟩
    rcases hb with ⟨_,⟨L⟩,ht,he,ha⟩|⟨_,a,b,hp,ha,_,ht,he,_⟩
    · exact ⟨ht,by omega,_,_,pivot_sites hm L,ha L⟩
    exact ⟨ht,he,a,b,hp.1,ha⟩
  exact .inr ⟨ho,hb,hl.1,he⟩

def SafeRoot (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∀ X : Wiring C.packing G, Written d C X w → Normal X r →
    ∀ k, Leaves d C w r k → ¬ Difficult X r k

theorem safe (hs : SafeRoot d C r) : Paid C d := by
  by_contra hh
  obtain ⟨X,hw,hm,_,k,hl,_,ho⟩ := failure hh r
  exact hs X hw hm k hl (difficult ho hm)

end ArmPay

end Poly.Layout.Physical
