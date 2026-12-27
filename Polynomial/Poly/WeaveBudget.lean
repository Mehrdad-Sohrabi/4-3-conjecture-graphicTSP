import Poly.WeaveMask

/-! # Pricing typed local witnesses for the rows actually emitted -/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts

variable {I : Type} [Fintype I] {p : I → ℝ} {u : I → Common} {v : Fin n}

def Priced (X : Wiring C.packing G) (v : Fin n) (k : C.Piece)
    (p : I → ℝ) (u : I → Common) (s : List ℕ) (rows : I → Rows) (fee : ℝ) :=
  ∃ M : I → Piece (Fin n),
    (∀ i, Feasible G v X.level (fiber k) (load n (u i) s) (M i)) ∧
    (∀ i a b, Even (M i a b + tourMatrix n (rows i) a b)) ∧
    ∑ i, p i * (3 * Gap.length (M i)) ≤ fee

theorem price_table {t : Station} {fee : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hf : ∀ i, Fits G v X.level (u i) (fiber k) t.1.1.verts)
    (ht : Earns G (fiber k) v X.level u p t fee) :
    Priced X v k p u t.1.1.verts
      (fun i => best (hostRows (graphInput G),u i) (offer n (u i) t)) fee := by
  obtain ⟨q,hq,hc⟩ := ht
  have ha (i) := best_of (hostRows_codes G) (hf i) (hq i)
  refine ⟨_,fun i => (ha i).1,fun i a b => ⟨_,rfl⟩,le_trans ?_ hc⟩
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i).2 (hp i)

theorem price_sum (h : Recorded d C) {f : I → ℕ → Rows} {Y : Masks} {cost : C.Piece → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hb : ∀ i, ∀ e ∈ (u i).2.2, e.1 < n)
    (hm : ∀ i, extract (ofSimpleGraph G) (merge d (f i)) ∈ Y)
    (hz : ∀ k, Priced X v k p u (vertices d (name d C k)) (fun i => f i (name d C k)) (cost k))
    (hc : ∑ k, cost k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect) :
    Bounds C Y := by
  unfold Priced at hz
  choose M hM he hcost using hz
  let m (i : I) := fun k => M k i
  refine ⟨I,inferInstance,p,fun i => total (m i),hp,hs,?_,?_,?_⟩
  · intro i
    refine glue (owner:=part C.packing) (cells:=fiber)
      (lists:=fun k => vertices d (name d C k)) (base:=v) (h:=X.level) (p:=u i)
      (fun _ _ => mem_fiber) ?_ (fun k => (vertex_spec h k).2) (hb i) (fun k => hM k i)
    intro k a ha b hb
    unfold Wiring.level
    rw [mem_fiber.mp ha,mem_fiber.mp hb]
  · intro i
    exact ⟨_,hm i,mask_correct h (f i) (m i) (fun k => he k i)⟩
  simp only [Assembly.sum_length,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun k _ => hcost k).trans hc

end Poly.Weave.Hybrid
