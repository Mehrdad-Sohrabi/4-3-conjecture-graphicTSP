import Gap.EarSpokes

/-! # The full tour bound when all members are ordinary

Starting at any ordinary root, choose the complete ear system, then
assign all ranks before the common parity draw. The arm, single center,
paired center and three-spoke rules cover all cases. Every other member
is charged at most four times its size on average in tripled prices,
with transfers between centers within the same ear. The root saves four.
-/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Missing Accounts Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)

theorem ordinary_rules_on {S : Finset C.Piece} (ho : ∀ k ∈ S, C.Ordinary k) :
    X.RulesOn C.coordinates S := by
  refine ⟨fun k h => X.arm k (ho k h),fun k h => X.center_rule (ho k h),?_,?_,?_⟩
  · intro k hk ht hd hc
    rw [C.coordinates_ordinary (ho k hk)] at ht
    have hh := X.odd_pay _ ht hd (card_pos.mp (by omega))
    rw [hc] at hh
    apply GateCan.mono hh
    norm_num
    linarith
  · intro k hk ht hd hc
    rw [C.coordinates_ordinary (ho k hk)] at ht
    have hh := X.odd_pay _ ht hd (card_pos.mp (by omega))
    rw [hc] at hh
    apply GateCan.mono hh
    norm_num
    linarith
  intro k hk ht hd h hc he
  rw [C.coordinates_ordinary (ho k hk)] at ht he
  exact X.direct _ ht hd h hc he C.subcubic

theorem ordinary_rules (ho : ∀ k, C.Ordinary k) : X.Rules C.coordinates :=
  X.ordinary_rules_on (fun k _ => ho k)

end Gap.Ear.Wiring

namespace Gap.Cover
open Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G)

/-- Ordinary members alone give the full root saving, without any
    hypothesis on a rounding oracle, the quotient degree, or the number
    of cycles. The tour is on the original vertex type of the host. -/
theorem ordinary_tour (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (ho : ∀ k, C.Ordinary k) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let k := C.owner v
  obtain ⟨X,old,ht⟩ := C.ordinary_system hg hn ho k
  exact X.global (X.ordinary_rules ho) k ht v
    (X.root k (ho k) (X.root_empty ht) v (mem_fiber.mpr rfl))

end Gap.Cover
