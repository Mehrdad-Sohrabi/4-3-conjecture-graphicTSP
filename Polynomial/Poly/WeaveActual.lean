import Poly.WeaveActualRows

/-! # Pair prices for the tagged members of the executed recipe

The test uses incidence sets, degree and cut conditions, and the numerical
allowance. It calls neither an abstract cost oracle nor a table witness.
-/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel Poly.Weave.Hybrid Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
    {v : Fin n} {a b : ↥(fiber k)}

noncomputable def pairQuote (X : Wiring C.packing G) (r k : C.Piece) (m : ℕ) :=
  limit r k + 2 * ((demand X r k : ℝ) - C.allowance k - m)

theorem quote_eq {m : ℕ} (hp : GateAt X P k) (hv : C.owner v = r) :
    pairQuote X r k m = 4 * ((fiber k).card : ℝ) - 2 * (m : ℝ) + toll X P v k := by
  rw [pairQuote,exit_rate hp,demand_eq hv,limit]
  by_cases he : k = r <;> simp only [he,ite_true,ite_false,
    Nat.cast_add,Nat.cast_zero,Nat.cast_ofNat,Wiring.base] <;> ring

theorem actual_quote (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hg : TwoConnected G) (hv : C.owner v = r) (hl : Leaves d C w r k)
    {m : ℕ} (hd : PairLevel X k m) :
    Remainder d X r w v k (pairQuote X r k m) := by
  obtain ⟨P,hq,lp⟩ := local_plan h hw r
  have ho := down hm.1 hm.2.1
  have hz := valid_plan h hw _ hq (lp.safe ho (hm.plain_prices hg))
  have he : v ∉ fiber k → X.Outlet k := by
    intro h'
    exact hm.2.1 k (fun he => h' (mem_fiber.mpr (hv.trans he.symm)))
  have hp := tagged h hw hm lp hl
  rw [quote_eq hp hv]
  exact level_rows h hw ho he hz hp hd

theorem paid_pair (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hg : TwoConnected G) (hv : C.owner v = r)
    (hl : Leaves d C w r k) (hd : PairDue X r k) :
    Remainder d X r w v k (limit r k) := by
  obtain ⟨m,hm',hc⟩ := hd.level
  obtain ⟨q,hq,ht⟩ := actual_quote h hw hm hg hv hl hm'
  refine ⟨q,hq,ht.trans ?_⟩
  unfold pairQuote
  have hn := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add] at hn
  linarith

theorem pair_funding (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hg : TwoConnected G) (hv : C.owner v = r)
    (hs : ∀ k, Leaves d C w r k → PairDue X r k) :
    Funding d X r w v :=
  ⟨limit r,fun k hl => paid_pair h hw hm hg hv hl (hs k hl),le_rfl⟩

/-- A strict branch can pay for a neighboring deficit. Only the sum
of the residual inequalities must hold. -/
theorem pooled_pairs (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hg : TwoConnected G) (hv : C.owner v = r)
    (m : C.Piece → ℕ) (hs : ∀ k, Leaves d C w r k → PairLevel X k (m k))
    (hc : ∑ k ∈ univ.filter (Leaves d C w r), demand X r k ≤
      ∑ k ∈ univ.filter (Leaves d C w r), (C.allowance k + m k)) :
    Funding d X r w v := by
  refine ⟨fun k => pairQuote X r k (m k),
    fun k hl => actual_quote h hw hm hg hv hl (hs k hl),?_⟩
  have hn := Nat.cast_le (α:=ℝ) |>.mpr hc
  simp only [Nat.cast_sum,Nat.cast_add,sum_add_distrib] at hn
  simp only [pairQuote,sum_add_distrib,← mul_sum,sum_sub_distrib]
  linarith

end Poly.Layout.Physical
