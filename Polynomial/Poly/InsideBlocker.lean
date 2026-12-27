import Poly.InsideReductions

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

theorem written_unique {Y : Wiring C.packing G} (h : Written d C X w) (h' : Written d C Y w) :
    X = Y := by
  have he : X.labels = Y.labels := Finset.ext fun e => (h.1 e).trans (h'.1 e).symm
  have hr : X.rank = Y.rank := funext fun k => (h.2 k).trans (h'.2 k).symm
  cases X
  cases Y
  congr

theorem blocked_at (hf : ¬ Transfers.InBudget C d) (r : C.Piece) : InnerBlocker d C r := by
  by_contra hs
  have hx : ¬ InteriorPaid C d := fun hh => hf (.inl (.inr hh))
  have hu : ¬ InnerLoansPaid C d := fun hh => hf (.inr (.inr hh))
  apply hu
  refine ⟨r,?_⟩
  intro j w l h' X hw hm hb ha v hv Q hz hi
  by_cases ht : InternalPool d X w r
  · exfalso
    apply hx
    refine ⟨r,?_⟩
    intro j' w' l' h Y hy hm' hb' _ v' hv' Q' hz' hi'
    have he : X = Y := written_unique hw hy
    subst Y
    exact internal_pool_rows h hy hm' hv' hz' hi' ht
  exact clear_internal h' hw hm hv hz hi ha fun k hk =>
    hs ⟨X,hw,hm,hb,ht,k,hk⟩

/-- Each witness concerns the very same wiring determined by the output.
The physical member may differ between the two gate tables. -/
def Simultaneous (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧
    ¬InternalPool d X w r ∧ ¬PairBudget d X w r ∧
    (∃ k, Leaves d C w r k ∧ ForcedMember X r k) ∧ ∃ k, InnerFailure d X w r k

theorem simultaneous (hf : ¬ Transfers.InBudget C d) (hu : Unpaid d C r) :
    Simultaneous d C r := by
  obtain ⟨X,hx,hm,hb,hi,hh⟩ := blocked_at hf r
  obtain ⟨Y,hy,_,_,hp,hk⟩ := forced_root hu
  have he := written_unique hx hy
  subst Y
  exact ⟨X,hx,hm,hb,hi,hp,hk,hh⟩

end Poly.Layout.Physical
