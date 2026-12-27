import Poly.BlockValue
import Poly.Dispatch

/-! # Reduction of the full target to a single nonseparable block
Blocks use the vertices and edge indices of the original instance.
In particular, the scope of the local algorithm never includes an
advice string depending on an optimal fractional solution.
-/
namespace Poly.Block
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime

def SolverSpec (f : Routine) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
    let H := ofSimpleGraph G
    ∀ b ∈ blocks (H,0), (H.sub b.2.1 b.2.2).Nonsep → 2 ≤ b.2.1.length →
      Realizes H b (f (H,b)) ∧
      ∀ w : ℕ → ℝ, LocalLP H b w → InBudget H b (f (H,b)) w

theorem global_bound {f : Routine} (hs : SolverSpec f) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hn : 4 ≤ n) (hg : G.Connected) :
    let H := ofSimpleGraph G
    H.IsTour (H.mult (batch f H)) ∧ 3 * ((batch f H).sum : ℝ) ≤ 4 * (Gap.LP G - 1) := by
  let H := ofSimpleGraph G
  let bs := blocks (H,0)
  have hw : H.WF := wf_ofSimpleGraph G
  have hc : H.IsConnected := (isSimpleConn_ofSimpleGraph (by omega) hg).2.1
  have hr : 0 ∈ H.verts := List.mem_range.mpr (by omega : 0 < n)
  have hb : BlocksOK H 0 bs := isBlocksAlg_blocks.2 H 0 hw hc hr
  have ht (b) (hm : b ∈ bs) := hs G hn hg b hm (hb.1 b hm).2.2.2.2.2 (hb.1 b hm).2.2.2.1
  refine ⟨combine_tour hc hb (fun b hm => (ht b hm).1),?_⟩
  have hn' : 4 ≤ H.card := by simpa [H,card_ofSimpleGraph] using hn
  have hh : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  obtain ⟨x,hx,he⟩ := Gap.LP_attained ((Gap.feasible_iff_connected hh).mpr hg)
  have hp := combine_bound (f:=f) (H:=H) (bs:=bs) (w:=weights G x)
    (fun b hm => (ht b hm).2 _ (projection hx hb hm))
  rw [(hb.2.1.map (weights G x)).sum_eq,global_cost hx,he] at hp
  change 3 * ((group f H bs).sum : ℝ) ≤ _
  rw [length_group]
  linarith [saves hn' hb]

theorem reduce {f : Routine} (hf : ComputableInPolyTime f encCall (encList encUnary))
    (hs : SolverSpec f) : Solves (tour f) := by
  apply by_bound (supply_time hf)
  intro n G hn hg _
  have h := global_bound hs G hn hg
  have hm : batch f (ofSimpleGraph G) ∈ supply f (graphInput G) := by
    simp [supply,mgraphOfInput_graphInput]
  have hle := (finish_spec (by omega) hg _).2.2 _ hm h.1
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by norm_num)) h.2

end Poly.Block
