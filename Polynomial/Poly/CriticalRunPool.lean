import Poly.CriticalRun

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


theorem protected_pool (hm : Normal X r)
    (hp : ∀ k, Leaves d C w r k → InternalDue X r k ∨ TripleDebt X r k)
    (hc : ((univ.filter (Leaves d C w r)).filter (TripleDebt X r)).card ≤
      ((univ.filter (Leaves d C w r)).filter (Backer X r)).card) :
    InternalPool d X w r := by
  have hx (k) (hk : Leaves d C w r k) : ∃ m, InternalLevel X k m ∧
      internalDemand X r k + (if Backer X r k then 1 else 0) ≤
        C.allowance k + m + (if TripleDebt X r k then 1 else 0) := by
    by_cases hb : Backer X r k
    · rw [ite_eq_left hb]
      obtain ⟨m,hl,hm'⟩ := hb
      exact ⟨m,hl,by omega⟩
    rw [ite_eq_right hb,add_zero]
    rcases hp k hk with ⟨m,hl,hm'⟩|ht
    · exact ⟨m,hl,by omega⟩
    rw [ite_eq_left ht]
    exact ⟨3,ht.level hm⟩
  choose! m hl ht using hx
  refine ⟨m,hl,?_⟩
  have hs := sum_le_sum (s:=univ.filter (Leaves d C w r)) (fun k hk =>
    ht k (mem_filter.mp hk).2)
  rw [sum_add_distrib,sum_add_distrib] at hs
  rw [card_filter,card_filter] at hc
  omega

theorem protected_pool_root (hm : Normal X r) (hr : Leaves d C w r r) (ho : RingOffer X r r)
    (hp : ∀ k, Leaves d C w r k → InternalDue X r k ∨ TripleDebt X r k)
    (hc : ((univ.filter (Leaves d C w r)).filter (TripleDebt X r)).card ≤ 1) :
    InternalPool d X w r :=
  protected_pool hm hp (hc.trans (card_pos.mpr ⟨r,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,offered_root_backer hm ho⟩⟩))

end Poly.Layout.Physical
