import Poly.InsideLimits

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

/-- All four failed local estimates must concern a single computed layout.
The witnesses need not be the same member. -/
def Collision (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧
    ¬ InternalPool d X w r ∧ ¬ PairBudget d X w r ∧
    (∃ i, Leaves d C w r i ∧ ForcedMember X r i) ∧
    (∃ j, Leaves d C w r j ∧ Mandate.Remaining X r j ∧ LimitGap X r j) ∧
    (∃ k, InnerFailure d X w r k) ∧
    (∃ v : Fin n, C.owner v = r ∧ ∃ m, Loans.Shortage d X w r v m)

theorem collision (hf : ¬ Transfers.InBudget C d) (hu : Unpaid d C r)
    (hs : Loans.ShortAt d C r) : Collision d C r := by
  obtain ⟨X,hw,hm,hb,hi,hp,ho,he⟩ := simultaneous hf hu
  obtain ⟨Y,hy,_,_,hv⟩ := hs
  have hxy := written_unique hw hy
  subst Y
  refine ⟨X,hw,hm,hb,hi,hp,ho,?_,he,hv⟩
  by_contra ht
  apply hf
  apply Or.inl
  apply Or.inr
  apply clear_paid (r:=r)
  intro Z hz _ j hj ha hh
  have hx := written_unique hw hz
  subst Z
  exact ht ⟨j,hj,ha,hh⟩

theorem collision_paid (h : Recorded d C) (hg : TwoConnected G) (hn : ¬ Collision d C r) :
    Transfers.InBudget C d := by
  by_contra hf
  have hu := unpaid h hg (fun hh => hf (.inl (.inl (.inr hh)))) r
  have hs := Loans.short_at h hg (fun hh => hf (.inr (.inl hh))) r
  exact hn (collision hf hu hs)

end Poly.Layout.Physical
