import Poly.CutMachine
import Poly.CutKernel
import Poly.CutPrimitive
import Gap.AdaptiveConnectivity
/-! # Complete tree from the labelled input

Each leaf carries the hypotheses of the primitive leaf machine. At every
triple split both children retain edge connectivity three.
-/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}
open Gap.Adaptive Gap.Adaptive.Peripheral

theorem leaf_cubic (h : Kernel G) (hn : options G = []) : Cubic3 G := by
  refine ⟨h.wf,h.cubic,?_⟩
  intro A ha hi hj
  have he : Obstruction.boundary G A = delta G A := by
    ext e
    rw [Cubic3.cross_mem,boundary]
    tauto
  rw [he]
  exact no_pair h (List.append_eq_nil_iff.mp hn).1 _ ⟨ha,hi,hj⟩

theorem leaf_simple (h : Kernel G) (hn : options G = []) (hc : G.card ≠ 2) :
    SimpleStars G := by
  apply (leaf_cubic h hn).simple
  rw [List.toFinset_card_of_nodup h.wf.nodup]
  change 3 ≤ G.card
  have := h.order
  omega

theorem leaf_three (h : Kernel G) (hn : options G = []) :
    ThreeConnected G := (leaf_cubic h hn).three

theorem Kernel.edges (h : Kernel G) : G.card*3 = 2*G.edges.length := by
  have he := GraphicTSP.Matching.sum_degIn_verts h.wf (fun _ => True)
  rw [sum_congr rfl fun v hv => (GraphicTSP.Matching.degIn_true v).trans
    (h.cubic v (List.mem_toFinset.mp hv)),sum_const,smul_eq_mul,
    List.toFinset_card_of_nodup h.wf.nodup] at he
  simpa [MGraph.card] using he

theorem Kernel.bridge (h : Kernel G) : G.NoBridge :=
  fun e => h.bridgeless.2 e _ (h.wf.fst_mem e) _ (h.wf.snd_mem e)

inductive Complete : MGraph → Script → Prop where
  | leaf {G : MGraph} (h : Kernel G) (hn : options G = []) (hp : Primitive G)
      (hc : Cubic3 G) : Complete G [job G]
  | fork {G : MGraph} {S : Ids} {u v : Script}
      (h : Kernel G) (hs : Split G S) (he : S = pick G)
      (ht : ¬pair G S → Strong (child G S true) 3 ∧ Strong (child G S false) 3)
      (hl : Complete (child G S true) u) (hr : Complete (child G S false) v) :
      Complete G (u ++ v ++ [join G S])

theorem done (h : Kernel G) (k : ℕ) (hk : G.card ≤ k) : Complete G (build G k) := by
  induction k generalizing G with
  | zero => have := h.order;omega
  | succ k ih =>
    by_cases hn : options G = []
    · rw [stop hn]
      exact .leaf h hn (primitive h hn) (leaf_cubic h hn)
    rw [branch hn]
    have hs := picked hn
    refine .fork h hs rfl (fun hp => ⟨child_strong h hs (triple_priority h hp) _,
      child_strong h hs (triple_priority h hp) _⟩) ?_ ?_
    · exact ih (child_kernel h hs true) (Nat.le_of_lt_succ ((hs.shrink true).trans_le hk))
    exact ih (child_kernel h hs false) (Nat.le_of_lt_succ ((hs.shrink false).trans_le hk))

theorem tree_spec (hw : G.WF) (hc : G.IsCubic) (hb : G.IsBridgeless) (hn : 2 ≤ G.card) :
    Complete G (tree G) ∧ (tree G).length ≤ 2 * G.card := by
  exact ⟨done ⟨hw,hc,from_bridgeless hb,hn⟩ _ le_rfl,
    (length_build G _ hn).trans (by unfold Tree.potential;split <;> omega)⟩

end Poly.Cut
