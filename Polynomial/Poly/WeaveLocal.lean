import Poly.WeaveRun
import Poly.WeaveBudget

/-! # Common-law local prices for direct, switched and terminal members -/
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

variable {I : Type} [Fintype I] {p : I → ℝ} {x : I → List Bool} {v : Fin n}
  {U tags : List ℕ} {A : Outer.Table} {q : ℝ}

def DirectPrice (X : Wiring C.packing G) (v : Fin n) (d : Record) (U : List ℕ)
    (k : C.Piece) (p : I → ℝ) (B : I → X.Wire → Bool) (q : ℝ) :=
  ∃ R ⊆ ({v} : Finset (Fin n)), ∃ M : I → Piece (Fin n),
    (∀ i, Local G X.a X.b (fiber k) R X.level (B i) (M i)) ∧
    (∀ i, Reflects X.a X.b (fiber k) (swap (family d X U) (B i)) (M i)) ∧
    ∑ i, p i * (3 * Gap.length (M i)) ≤ q

def Price (X : Wiring C.packing G) (v : Fin n) (d : Record) (w : Solution)
    (U tags : List ℕ) (k : C.Piece) (p : I → ℝ) (x : I → List Bool)
    (B : I → X.Wire → Bool) (q : ℝ) :=
  if name d C k ∈ tags then
    Earns G (fiber k) v X.level (fun i => shared ((graphInput G,d),v.val) w (x i))
      p (station (graphInput G,d) w (name d C k)) q
  else DirectPrice X v d U k p B q

noncomputable def flags (h : Recorded d C) (hw : Written d C X w) (x : I → List Bool)
    (i : I) (e : X.Wire) :=
  (graph (graphInput G,d) w.1).bits (x i) ((encoding h hw).idx e)

theorem local_price (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Accounts.Law X.a X.b p (flags h hw x))
    (hr : Price X v d w U tags k p x (flags h hw x) q) :
    Priced X v k p (fun i => shared ((graphInput G,d),v.val) w (x i))
      (vertices d (name d C k)) (fun i => entry ((graphInput G,d),v.val) w
        ((graph (graphInput G,d) w.1,A),U) tags (x i) (name d C k)) q := by
  unfold Price at hr
  by_cases hk : name d C k ∈ tags
  · rw [ite_eq_left hk] at hr
    obtain ⟨hs,hf⟩ := vertex_spec h k
    simp only [entry,List.contains_iff_mem,hk,ite_true,order_eq h]
    apply price_table hz.pos _ hr
    intro i
    refine ⟨hs,hf,rfl,ranks_eq h hw,?_⟩
    intro a ha b hb
    unfold Wiring.level
    rw [mem_fiber.mp ha,mem_fiber.mp hb]
  rw [ite_eq_right hk] at hr
  obtain ⟨R,hR,M,hl,hp,hc⟩ := hr
  refine ⟨M,?_,?_,hc⟩
  · intro i
    exact feasible_of_local ((addressed h hw ho).tracks (x i)) (vertex_spec h k).2
      (fun _ => rfl) (fun a _ => hz.even i a) hR (hl i)
  intro i a b
  simp only [entry,compile,List.contains_iff_mem,hk,ite_false]
  rw [read_copies h hw ho]
  exact hp i a b

end Poly.Weave.Hybrid
