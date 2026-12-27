import Poly.Final
import Poly.CubicResult

/-! # A local solver for cubic blocks of arbitrary size

Preserve the original vertex numbers. The ordered list of inside edge
indices gives the inverse translation for the returned multiplicities.
No bound on a vertex label in terms of the local order is needed.
-/
namespace Poly.Block.Family
open GraphicTSP GraphicTSP.MGraph GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {w : ℕ → ℝ}

def part (p : Call) := p.1.induce p.2.2.1

def liftBest (p : Call) :=
  p.1.liftSol p.2.2.1 ((Cubic.best (part p)).take (part p).edges.length)

theorem part_time : ComputableInPolyTime part encCall encMGraph := by
  unfold encCall encEntry part MGraph.induce
  simp only [show ∀ (G : MGraph) (i : ℕ), G.edges.getD i (0,0) = G.endsN i from fun _ _ => rfl]
  polytime

theorem lift_time : ComputableInPolyTime liftBest encCall (encList encUnary) := by
  have h := Cubic.best_time.comp part_time
  have ht := part_time
  unfold liftBest
  unfold encCall encEntry at *
  polytime

theorem order (L : Chart G b) : (part (ofSimpleGraph G,b)).card = b.2.1.length :=
  MGraph.card_induce (wf_ofSimpleGraph G).1 L.vertices L.nodup

theorem good (L : Chart G b) (hw : LocalLP (ofSimpleGraph G) b w)
    (hs : (ofSimpleGraph G).IsSimple)
    (hl : 4 ≤ b.2.1.length)
    (hc : (part (ofSimpleGraph G,b)).IsCubic)
    (hn : (part (ofSimpleGraph G,b)).IsBridgeless) :
    Good (ofSimpleGraph G) b (liftBest (ofSimpleGraph G,b)) w := by
  let H := ofSimpleGraph G
  let J := H.induce b.2.1
  have he : J.card = b.2.1.length := order L
  have hj : J.IsSimple := hs.induce _
  have hk : Cut.Kernel J := ⟨hj.1,hc,Cut.from_bridgeless hn,by omega⟩
  have ht := Cubic.estimate hk hn.1 (Cut.simple_credit hk hj (by omega))
  let l := Cubic.best J
  have heq : H.mult (liftBest (H,b)) = H.liftFun b.2.1 (J.mult l) :=
    MGraph.mult_liftSol_take l
  refine ⟨realizes_of_conn ?_ (fun i hi => (L.ok i hi).2),?_⟩
  · rw [heq]
    refine ⟨insideOn_liftFun _,(connOn_liftFun_iff L.vertices _).mpr ht.1.2,?_⟩
    intro v hv
    have hev := ht.1.1 v (MGraph.mem_induce_verts.mpr ⟨L.vertices hv,hv⟩)
    rw [Nat.even_iff] at hev
    rw [degOf_liftFun,hev]
    simp
  rw [InBudget,save,ite_eq_left hl,heq,size_liftFun]
  have hcard := (L.feasible hw).card_le (by rw [L.order]; exact L.size)
  rw [L.price,L.order] at hcard
  have hsize : 3 * J.size (J.mult l) + 4 ≤ 4 * b.2.1.length := by
    rw [← he]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (MGraph.size_mult_le _)) 4) ht.2
  have hreal : 3 * (J.size (J.mult l) : ℝ) + 4 ≤ 4 * (b.2.1.length : ℝ) := by
    exact_mod_cast hsize
  exact hreal.trans (mul_le_mul_of_nonneg_left hcard (by norm_num))

end Poly.Block.Family
