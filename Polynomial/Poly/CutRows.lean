import Poly.CutResult

/-! # Linear support of the distribution returned by the Turing machine -/

namespace Poly.Cut
open GraphicTSP Poly.Coupling Poly.Coupling.Source
open Poly.Coupling.Stack Poly.Coupling.Stack.Bits
variable {G : MGraph}

theorem joined_rows (a b : Program) (w : Code) :
    leafRows (render (Source.join a b w)) = leafRows (render a) + leafRows (render b) := by
  rw [render_join]
  simp [leafRows,concat,empty]

theorem support_sum (h : Kernel G) (k : ℕ) (hk : G.card ≤ k) :
    leafRows (render (Source.compile G k)) ≤ max 3 (4 * G.card - 8) := by
  induction k generalizing G with
  | zero => have := h.order;omega
  | succ k ih =>
    by_cases hn : options G = []
    · rw [Source.compile_leaf hn]
      by_cases hh : G.card = 2
      · rw [ite_eq_left hh]
        exact le_max_left _ _
      rw [ite_eq_right hh]
      have he := h.edges
      have hd : 0 < G.edges.length := by have := h.order;omega
      have hf := (primitive_factors (primitive h hn) (leaf_simple h hn hh) (leaf_three h hn)
        h.bridge ⟨0,hd⟩).2
      have hr : leafRows (render [(none,some (G,0))]) = (factors (G,0)).cells.length := by
        simp only [render,List.map_singleton,leafRows,List.sum_singleton]
        rfl
      rw [hr]
      exact hf.rows.trans (by have := h.order;omega)
    rw [Source.compile_join hn,joined_rows]
    have hp := picked hn
    have hs := hp.shape
    have hc (b : Bool) :=
      ih (child_kernel h hp b) (Nat.le_of_lt_succ ((hp.shrink b).trans_le hk))
    have hl := hc true
    have hr := hc false
    omega

theorem support (h : Kernel G) :
    (Source.evaluate G).cells.length ≤ max 3 (4 * G.card - 8) :=
  (evaluate_spec hub_rule splice_rule h).2.2.1.trans (support_sum h _ le_rfl)

end Poly.Cut
