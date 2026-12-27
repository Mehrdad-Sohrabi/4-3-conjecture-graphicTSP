import Poly.CycleRunBody
import Gap.EarSpokes

/-! # Three spokes cost at most two per row -/
namespace Poly.CycleRun
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Poly.Weave Poly.Weave.Hybrid
variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {v : Fin n}
  {a b c : ↥(fiber k)}

theorem three_paid (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (hz : Outer.Bundled (encoding h hw) P l)
    (hx : X.OnlyOut k) (h₃ : (X.outs k).card = 3) (t : Trio) :
    ∑ i, weight l i * (3 * ((pay (rowAt G d w v l i)
      (install (graphInput G,d) w (name d C k) t)).length : ℝ)) ≤ 6 := by
  let B := (encoding h hw).row l
  let u := install (graphInput G,d) w (name d C k) t
  let g := rowAt G d w v l
  have hb : Gap.Accounts.Law X.a X.b (weight l) B := (order_independent X).symm.law hz.accounts
  have hd (i) : Tracks X (fun e => B i (.inr e)) (g i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hm (i) : (pay (g i) u).length ≤ 2 := by
    have he : (outgoing (g i) u.1.1.verts).length =
        ((X.outs k).filter fun e => B i e).card := by
      rw [out_count (r:=g) (u:=u) hd (vertex_spec h k).2 i,← card_filter]
      refine card_bij (fun e _ => Sum.inr e) ?_ ?_ ?_
      · intro e he
        obtain ⟨hm,hs⟩ := mem_filter.mp he
        have ha := (mem_filter.mp hm).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha,
          fun h' => X.unequal e ((mem_fiber.mp ha).trans (mem_fiber.mp h').symm)⟩,hs⟩
      · exact fun _ _ _ _ eq => Sum.inr.inj eq
      intro e he
      obtain ⟨hm,hs⟩ := mem_filter.mp he
      obtain ⟨f,hf,rfl⟩ := outlet_label hm
      exact ⟨f,mem_filter.mpr ⟨hf,hs⟩,rfl⟩
    unfold pay
    dsimp only
    split
    · exact le_rfl
    rw [he]
    obtain ⟨z,hz'⟩ := X.spoke_even hx (B i) (hb.even i)
    have hh := card_filter_le (X.outs k) (fun e => B i e = true)
    omega
  have hi (i) : 3 * ((pay (g i) u).length : ℝ) ≤ 6 := by
    have ht : ((pay (g i) u).length : ℝ) ≤ 2 := by exact_mod_cast hm i
    linarith
  exact (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (hb.pos i)).trans
    (by rw [← sum_mul,hb.prob,one_mul])

end Poly.CycleRun
