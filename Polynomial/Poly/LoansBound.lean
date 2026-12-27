import Poly.LoansRuntime
import Poly.LoansCases

/-! # Closing the cost transfers using purely local terminal inequalities

The rare positive charges are covered by cheaper offers at other members.
All discounts are evaluated on the very same common law as the primary
run. The algorithm only tests integral row scores and never reads a
mathematical menu or a witness to its price. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire} {v : Fin n}

def LoansPaid (C : Cover G) (d : Record) :=
  ∃ r : C.Piece,
  let w := layout (job d C r)
  ∀ X : Wiring C.packing G, Written d C X w → Normal X r →
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ →
    (∀ k, Leaves d C w r k → Mandate.Remaining X r k) →
    ∀ v : Fin n, C.owner v = r → Loans.LocalCosts d X w r v

theorem loans_bound (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hs : LoansPaid C d) : Bounds C (loans (graphInput G,d)) := by
  obtain ⟨r,hs⟩ := hs
  obtain ⟨X,hw,hr,he,ha,hl,hb,hp,hx⟩ := Mandate.outcome h hg hn r
  let j := job d C r
  let w := layout j
  have ho := down hr he
  have hm : Normal X r := ⟨hr,he,ha,hl,fun k hk => hb.1 k (by simp [hk])⟩
  obtain ⟨P,hq,ht⟩ := local_plan h hw r
  obtain ⟨v,hv,hv'⟩ := anchored hg hm h hw ht
  have heq : @Finset.univ C.Piece SetLike.instFintype = (univ : Finset C.Piece) := by ext; simp
  simp only [Finset.compl_eq_univ_sdiff,heq] at hb hs
  have hc := hs X hw hm hb hx v hv
  have hz := valid_plan h hw _ hq (ht.safe ho hp)
  apply loans_tried h v hv (w:=w) rfl
  refine Hybrid.bounds h hw ho v (recipe j w).1.2 (switches j w) (Loans.tags j w v.val) hz
    (Loans.invoice X r) ?_ ?_
  · intro l k
    have hu := Loans.tag_iff (r:=r) (k:=k) (v:=v) h hw hz.bitLaw.valid.den_pos
    split
    · rename_i hh
      exact Loans.tagged hc (hu.mp hh)
    rename_i hh
    exact Loans.untagged h hw ho ht (hv' k) hc (mt hu.mpr hh)
  rw [heq]
  exact Loans.pool hb

end Poly.Layout.Physical
