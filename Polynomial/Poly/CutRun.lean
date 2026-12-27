import Poly.CutCombine
import Poly.KernelProfit

/-! # Uniform accounting for the computed tree -/
namespace Poly.Cut
open GraphicTSP Poly.Coupling Poly.Coupling.Source
open Poly.Coupling.Stack Poly.Coupling.Stack.Bits
variable {G : MGraph}

def largeCount (t : Script) := (t.map fun p =>
  if p.2.1 || p.1.1.card == 2 then (0:ℕ) else 1).sum

theorem plus (a b : Script) (G : MGraph) (S : Ids) :
    largeCount (a ++ b ++ [Cut.join G S]) = largeCount a + largeCount b := by
  simp [largeCount,Cut.join]

theorem once (p : Law Bits.Vector) (h : Valid p) : Bits.evaluate [(none,p)] = p := by
  have hc : Compiled op [(none,p)] p := .base _ h
  exact hc.correct modest

theorem run_seed (s : Seed) (p : Law Bits.Vector) (he : Source.leaf s = p) (h : Valid p) :
    run [(none,s)] = p := by
  have hh : render [(none,s)] = [(none,Source.leaf s)] := rfl
  unfold Source.run
  rw [Function.comp_apply,hh,he]
  exact once p h

theorem assembled (hu : HubRule) (hs : SpliceRule) (h : Kernel G) (k : ℕ)
    (hk : G.card ≤ k) : Induction G (Source.compile G k) (largeCount (build G k)) := by
  induction k generalizing G with
  | zero => have := h.order;omega
  | succ k ih =>
    by_cases hn : options G = []
    · rw [Source.compile_leaf hn,stop hn]
      by_cases hh : G.card = 2
      · rw [ite_eq_left hh,show largeCount [job G] = 0 by simp [largeCount,job,hh]]
        constructor
        · rw [Nat.cast_zero,mul_zero]
          exact tiny_bill h hh
        intro z hz
        have he : run [(none,none)] = Bits.triple :=
          run_seed none Bits.triple rfl triple_law.valid
        rw [he] at hz
        exact (tiny h hh hz).1
      rw [ite_eq_right hh,show largeCount [job G] = 1 by simp [largeCount,job,hh]]
      have hd : 0 < G.edges.length := by have := h.edges;have := h.order;omega
      have hp := primitive h hn
      have hi := leaf_simple h hn hh
      have hj := leaf_three h hn
      obtain ⟨hl,hf⟩ := primitive_factors hp hi hj h.bridge ⟨0,hd⟩
      constructor
      · rw [Nat.cast_one,mul_one]
        exact Charged.leaf (factors (G,0)) hl (Poly.Kernel.kernel_profit hp hi hj h.bridge ⟨0,hd⟩)
      intro z hz
      have he : run [(none,some (G,0))] = factors (G,0) :=
        run_seed (some (G,0)) (factors (G,0)) rfl hl.valid
      rw [he] at hz
      exact factor_degree hf z hz
    rw [Source.compile_join hn,branch hn,plus]
    have hp := picked hn
    exact combine hu hs h hp
      (ih (child_kernel h hp true) (Nat.le_of_lt_succ ((hp.shrink true).trans_le hk)))
      (ih (child_kernel h hp false) (Nat.le_of_lt_succ ((hp.shrink false).trans_le hk)))

theorem evaluate_spec (hu : HubRule) (hs : SpliceRule) (h : Kernel G) :
    BitLaw (Source.evaluate G) G.edges.length ∧
    (∀ z ∈ (Source.evaluate G).cells, DegreeTwo G z.value) ∧
    (Source.evaluate G).cells.length ≤ leafRows (render (program G)) ∧
    2 * (largeCount (tree G):ℚ) ≤ potential G.card (Source.evaluate G) (cycles G) := by
  have x := assembled hu hs h G.card le_rfl
  obtain ⟨hr,hm⟩ := x.bill.sound
  exact ⟨(certified hr).2.1,x.rows,(certified hr).2.2,hm⟩

end Poly.Cut
