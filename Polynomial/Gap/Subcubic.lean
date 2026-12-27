import Gap.Blocks
import Gap.Orient

/-! # Transfer of the subcubic block inequality to the full cut relaxation -/

namespace Gap
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

omit [DecidableEq V] in
theorem Subcubic.part (h : Subcubic G) (A : Finset V) : Subcubic (Blocks.part G A) := by
  intro v
  refine le_trans ?_ (h v.val)
  apply card_le_card_of_injOn (fun w : ↥A => w.val)
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he

variable (h : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
  4 ≤ Fintype.card W → TwoConnected H → Subcubic H →
    ∃ t, Tour H t ∧ 3 * length t ≤ 4 * (Fintype.card W : ℝ) - 2)
include h

private theorem subcubic_block_cost (hn : 4 ≤ Fintype.card V)
    (hG : TwoConnected G) (hx : Feasible G x) (hd : Subcubic G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 := by
  obtain ⟨t, ht, hb⟩ := h G hn hG hd
  exact ⟨t, ht, by linarith [hx.card_le (by omega)]⟩

/-- The subcubic inequality also holds on graphs with cut vertices. -/
theorem subcubic_of_block (hn : 2 ≤ Fintype.card V)
    (hx : Feasible G x) (hd : Subcubic G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 := by
  obtain ⟨t, ht, hc, _⟩ := Blocks.all_orders Subcubic Subcubic.part
    (subcubic_block_cost h) _ rfl hn hx hd
  exact ⟨t, ht, hc⟩

/-- Two or more blocks give the full additive improvement of Theorem 0.1. -/
theorem subcubic_of_block_cut (hn : 2 ≤ Fintype.card V)
    (hx : Feasible G x) (hd : Subcubic G) (hg : ¬ TwoConnected G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 4 := by
  obtain ⟨t, ht, _, hc⟩ := Blocks.all_orders Subcubic Subcubic.part
    (subcubic_block_cost h) _ rfl hn hx hd
  exact ⟨t, ht, hc hg⟩

end Gap
