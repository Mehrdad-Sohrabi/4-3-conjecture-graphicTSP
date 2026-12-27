import Poly.TrimOrder
import Poly.OrderDraft
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}
def canTrimWith (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (bonus : ℕ) : Bool :=
  enough (quote (Outer.Pruned.shrink (graph j.1 w.1) D) j.1.2 (physicalRanks j.1.2 w)
    j.2 i) (allowance j.1.2 i + bonus)

section
variable {α : Type} {e : α ↪ List Bool} {j : α → Job} {W : α → Solution}
    {I : α → ℕ} {D : α → List ℕ}

theorem canTrimWith_time {b : α → ℕ} (hb : ComputableInPolyTime b e encUnary) (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) (hd : ComputableInPolyTime D e EL) :
    ComputableInPolyTime (fun x => canTrimWith (j x) (W x) (I x) (D x) (b x)) e encBool := by
  have hg := graph_time.comp (hj.fst'.prod hw.fst')
  have hr := ranks_time hj.fst'.snd' hw
  unfold canTrimWith
  apply enough_time
  · apply quote_time _ hj.fst'.snd' hr hj.snd' hi
    exact reduce_time hg hd
  have ha := allowance_time hj.fst'.snd' hi
  fun_prop

end
def ScopePassWith (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) (A : List ℕ) (b : ℕ) :=
  let p := docket d C w r k A
  Mandate.least p ∈ Mandate.poles p ∧ 2 * (Mandate.total p (Mandate.least p) : ℝ) ≤ limit r k + 2 * b

theorem trim_cost_with (h : Recorded d C) (A : List ℕ) (b : ℕ) :
    enough (docket d C w r k A) (C.allowance k + b) ↔ ScopePassWith d C w r k A b := by
  let p := docket d C w r k A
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
  unfold enough ScopePassWith
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rw [hn,and_congr_right_iff]
  intro _
  change Mandate.total p (Mandate.least p) + (if decide (k = r) then 2 else 0) ≤
    2 * p.2.1.length + (C.allowance k + b) ↔ 2 * (Mandate.total p (Mandate.least p) : ℝ) ≤ limit r k + 2 * b
  rw [hl,← Nat.cast_le (α:=ℝ)]
  by_cases he : k = r <;> simp [limit,base,he] <;> constructor <;> intro hh <;> linarith


theorem canTrimWith_iff (h : Recorded d C) {A : List ℕ} {b : ℕ} :
    canTrimWith (job d C r) w (name d C k) A b = true ↔ ScopePassWith d C w r k A b := by
  have he : (name d C k == name d C r) = decide (k = r) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,(name_inj h).eq_iff]
  simp only [canTrimWith,quote,job,he,allowance_eq h]
  exact trim_cost_with h _ b


end Poly.Layout.Physical.Remote
