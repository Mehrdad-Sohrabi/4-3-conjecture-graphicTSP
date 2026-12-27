import Poly.SortedQuote

/-! # Exact interpretation of failures of the local test -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

open Gap.Ear.Wiring

noncomputable def limit (r k : C.Piece) :=
  base k + 2 * C.allowance k - if k = r then (4 : ℝ) else 0

noncomputable def inquiry (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) :=
  Mandate.instanceFor (graph (graphInput G,d) w.1) (row (fibers d) (name d C k))
    (physicalRanks d w) (decide (k = r))

def Pass (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) :=
  let p := inquiry d C w r k
  Mandate.least p ∈ Mandate.poles p ∧ 2 * (Mandate.total p (Mandate.least p) : ℝ) ≤ limit r k

theorem evaluated (h : Recorded d C) :
    enough (inquiry d C w r k) (C.allowance k) ↔ Pass d C w r k := by
  let p := inquiry d C w r k
  have hn : (Mandate.poles p).isEmpty = false ↔ Mandate.least p ∈ Mandate.poles p := by
    rw [List.isEmpty_eq_false_iff]
    constructor
    · intro he
      obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr he)
      exact (Mandate.least_spec hz).1
    exact fun h => List.ne_nil_of_mem h
  have hl : p.2.1.length = (fiber k).card := by
    obtain ⟨hv,he⟩ := cell h k
    exact hv.card.symm.trans (congrArg Finset.card he)
  unfold enough Pass
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rw [hn,and_congr_right_iff]
  intro _
  change Mandate.total p (Mandate.least p) + (if decide (k = r) then 2 else 0) ≤
    2 * p.2.1.length + C.allowance k ↔ 2 * (Mandate.total p (Mandate.least p) : ℝ) ≤ limit r k
  rw [hl,← Nat.cast_le (α:=ℝ)]
  by_cases he : k = r <;> simp [limit,base,he] <;> constructor <;> intro hh <;> linarith

theorem declining (h : Recorded d C) :
    name d C k ∈ declined (job d C r) w ↔ ¬Contraction.Plain k ∧ ¬Pass d C w r k := by
  have he : (name d C k == name d C r) = decide (k = r) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,(name_inj h).eq_iff]
  simp only [declined,job,setAside,List.mem_filter,name_mem h k,true_and,
    Bool.not_eq_true',Bool.or_eq_false_iff,quote,he,allowance_eq h]
  change plain d (name d C k) = false ∧ enough (inquiry d C w r k) (C.allowance k) = false ↔ _
  simp only [← Bool.not_eq_true,plain_iff h,evaluated h]

end Poly.Layout.Physical
