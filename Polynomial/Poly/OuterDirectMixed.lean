import Poly.OuterDirectSwitch
import Poly.OuterDirectModified

/-! # A common mask generator for direct and ordinary-circuit accounts -/

namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Assembly Poly.Block Poly.Block.Matrix Poly.Kernel Poly.Repair
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {F : Type} [Fintype F] {a b : F → Fin n} {z : Direct.Plan} {D : F → Finset F}

theorem switched_supports (d : Outer.Encoding a b z.1.1) (hd : ∀ i, d.name i = i.val)
    (ht : Descent d z.2 D) (k : Idx (joint z.1)) {m : Piece (Fin n)}
    (hr : Reflects a b univ (swap D (d.row (joint z.1) k)) m) :
    Supports G (switched (ofSimpleGraph G) z) m := by
  refine ⟨_,List.mem_map.mpr ⟨_,(joint z.1).cells.get_mem k,rfl⟩,?_⟩
  funext e
  rw [bits_mask]
  let i := leftEnd G e
  let j := rightEnd G e
  let y := ((joint z.1).cells.get k).value
  change decide (count z.1.1 (change z.1.1 z.2 y) (i.val,j.val) % 2 = 1) =
    decide (m i j % 2 = 1)
  rw [count_charged hd]
  have he : (fun f => z.1.1.bits (change z.1.1 z.2 y) (d.idx f)) =
      swap D (d.row (joint z.1) k) := funext (ht.read y)
  rw [he]
  have eq (a b : ℕ) (h : Even (a + b)) : decide (b % 2 = 1) = decide (a % 2 = 1) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    have := Nat.even_iff.mp h
    omega
  exact eq _ _ (hr i j)

def Mixed (C : Cover G) (z : Direct.Plan) : Prop :=
  ∃ (X : Wiring C.packing G) (d : Outer.Encoding X.a X.b z.1.1) (P : Fin n → Finset X.Wire)
    (D : X.Wire → Finset X.Wire)
    (v : Fin n) (roots : C.Piece → Finset (Fin n)) (price : C.Piece → ℝ),
    (∀ i, d.name i = i.val) ∧ Outer.Requests d z.1.2 P ∧ Bundle P X.a X.b ∧
    Descent d z.2 D ∧ (∀ k, roots k ⊆ {v}) ∧
    (∀ k, Modified G X.a X.b (fiber k) (roots k) X.level (price k) P (swap D)) ∧
    ∑ k, price k ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect

theorem Mixed.bounds (h : Mixed C z) : Bounds C (switched (ofSimpleGraph G) z) := by
  obtain ⟨X,d,P,D,v,roots,price,hd,hq,hb,ht,hr,hlocal,hcost⟩ := h
  have hu := hq.bundle (fun e => (X.physical e).ne) hb X.expanded
  have ho (k : C.Piece) (i : Fin n) (hi : i ∈ fiber k) (j : Fin n) (hj : j ∈ fiber k) :
      X.level i = X.level j := by
    unfold Wiring.level
    rw [mem_fiber.mp hi,mem_fiber.mp hj]
  obtain ⟨t,hm,hp,hs⟩ := assemble (owner:=part C.packing) (fun _ _ => mem_fiber)
    hr ho hu.accounts hu.positive (fun k => hu.equipped (fiber k)) hlocal
  exact ⟨_,inferInstance,_,t,hu.accounts.pos,hu.accounts.prob,hm,
    fun i => switched_supports d hd ht i (hp i),hs.trans hcost⟩

def Provides (f : Instance → List Direct.Plan) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
    ∀ C : Cover G, ∀ d, Trim.Recorded d C → ∃ z ∈ f (graphInput G,d), Mixed C z

theorem mixed_supplies {f : Instance → List Direct.Plan} (h : Provides f) :
    Supplies (choices f) := by
  intro n G hg hn C d hd
  obtain ⟨z,hz,hc⟩ := h hg hn C d hd
  simp only [choices,mgraphOfInput_graphInput]
  exact more hc.bounds fun _ hy => List.mem_flatMap.mpr ⟨z,hz,hy⟩

theorem mixed_solve {f : Instance → List Direct.Plan}
    (hf : ComputableInPolyTime f encInstance (encList encPlan)) (h : Provides f) :
    Solves (tour (Matrix.select (solver (choices f)))) :=
  Repair.reduction (choices_time hf) (mixed_supplies h)

end Poly.Outer.Direct
