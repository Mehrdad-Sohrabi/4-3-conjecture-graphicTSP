import Poly.SortedChoose

/-! # Exact switch prices -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


noncomputable def demand (X : Wiring C.packing G) (r k : C.Piece) :=
  (X.outs k).card + (if k = r ∨ CanHold X k then 0 else 1) + (if k = r then 2 else 0)

theorem meets_iff (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k) :
    meets (dropTable (job d C r) w) (gates ((graphInput G,d),w)) d (name d C r) (name d C k) ↔
      demand X r k ≤ 2 + C.allowance k := by
  simp only [meets,decide_eq_true_eq,count_out h hw ho,Bool.or_eq_true,beq_iff_eq,
    (name_inj h).eq_iff,covered_at h hw,allowance_eq h,demand]

theorem switch_iff (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k) :
    name d C k ∈ switches (job d C r) w ↔
      C.circlePart k ∧ name d C k ∈ declined (job d C r) w ∧ demand X r k ≤ 2 + C.allowance k := by
  rw [switches,List.mem_filter,show (job d C r).1.2 = d from rfl,round_at h,Bool.and_eq_true,List.contains_iff_mem]
  exact and_congr and_comm (and_congr_right fun _ => meets_iff h hw ho)

theorem terminal_iff (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k) :
    name d C k ∈ terminals (job d C r) w ↔
      name d C k ∈ declined (job d C r) w ∧ (C.circlePart k → 2 + C.allowance k < demand X r k) := by
  simp only [terminals,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,
    switch_iff h hw ho]
  exact and_congr_right fun hh => by simp [hh]

theorem demand_eq {v : Fin n} (hv : C.owner v = r) :
    demand X r k = charge X v k + (if k = r then 2 else 0) := by
  have he : v ∈ fiber k ↔ r = k := by rw [mem_fiber,← hv];rfl
  by_cases hk : k = r
  · subst k; simp [demand,charge,he]
  by_cases hc : CanHold X k <;> simp [demand,charge,he,hk,Ne.symm hk,hc]

end Poly.Layout.Physical
