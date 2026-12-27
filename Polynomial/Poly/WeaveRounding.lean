import Poly.WeaveLocal

/-! # Deterministic rounding under the local budget -/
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

theorem mixed_rows (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Accounts.Law X.a X.b p (flags h hw x)) (fee : C.Piece → ℝ)
    (ht : ∀ k, Price X v d w U tags k p x (flags h hw x) (fee k))
    (hc : ∑ k, fee k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect) {Y : Masks}
    (hm : ∀ i, output ((graphInput G,d),v.val) w ((graph (graphInput G,d) w.1,A),U)
      tags (x i) ∈ Y) : Bounds C Y := by
  let j : Job := ((graphInput G,d),v.val)
  let s : Script := ((graph (graphInput G,d) w.1,A),U)
  refine price_sum (X:=X) (v:=v) (u:=fun i => shared j w (x i))
    (f:=fun i => entry j w s tags (x i)) (cost:=fee)
    h hz.pos hz.prob (fun i => ((addressed h hw ho).tracks (x i)).1) ?_
    (fun k => local_price (A:=A) h hw ho hz (ht k)) hc
  intro i
  have hi := hm i
  unfold output at hi
  rw [mgraphOfInput_graphInput] at hi
  exact hi

def state (l : Coupling.Law (List Bool)) (i : Idx l) := (l.cells.get i).value

theorem of_modes (h : Recorded d C) (hw : Written d C X w) (v : Fin n)
    (U tags : List ℕ) {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
    (hz : Outer.Bundled (encoding h hw) P l) (fee : C.Piece → ℝ)
    (ht : ∀ k, if name d C k ∈ tags then
      Earns G (fiber k) v X.level (fun i => shared ((graphInput G,d),v.val) w (state l i))
        (weight l) (station (graphInput G,d) w (name d C k)) (fee k)
      else ∃ R ⊆ ({v} : Finset (Fin n)), Mode d U X k R (fee k) P) :
    ∀ k, Price X v d w U tags k (weight l) (state l) (flags h hw (state l)) (fee k) := by
  intro k
  specialize ht k
  unfold Price
  split
  next he => rw [ite_eq_left he] at ht; exact ht
  next he =>
    rw [ite_eq_right he] at ht
    obtain ⟨R,hR,hM⟩ := ht
    exact ⟨R,hR,hM.valid (weight l) ((encoding h hw).row l)
      ((order_independent X).symm.law hz.accounts) hz.positive (hz.equipped (fiber k))⟩

end Poly.Weave.Hybrid
