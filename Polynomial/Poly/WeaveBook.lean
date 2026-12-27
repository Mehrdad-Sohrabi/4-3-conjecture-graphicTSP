import Poly.WeaveRate
import Poly.WeavePermit

/-! # Combining the local terminal and private prices on every offered row -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}
variable {I : Type} [Fintype I] {weight : I → ℝ} {u : Station} {r : I → Common}
open Gap.Ear Gap.Contraction
variable {C : Cover G} {rs : List Row} {us : List Station}

def line (n : ℕ) (us : List Station) (p : Common) : Row := (p,us.map (offer n p))

def Priced (C : Cover G) (us : List Station) (r : I → Common) (weight : I → ℝ) :=
  ∃ (X : Wiring C.packing G) (v : Fin n) (index : C.Piece ≃ Fin us.length)
    (D : I → ↥X.labels → Bool) (price : C.Piece → ℝ),
    (∀ i, 0 ≤ weight i) ∧ (∑ i, weight i) = 1 ∧
    (∀ i, Tracks X (D i) (r i).2.2) ∧ (∀ i, (r i).1 = v.val) ∧
    (∀ i, ∀ j : Fin n, (r i).2.1.getD j.val 0 = X.level j) ∧
    (∀ k, Inside G (fiber k) (us.get (index k)).1.1) ∧
    (∀ k, Earns G (fiber k) v X.level r weight (us.get (index k)) (price k)) ∧
    ∑ k, price k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect

theorem Priced.supported (h : Priced C us r weight)
    (hr : ∀ i, line n us (r i) ∈ rs) : Supported C rs := by
  obtain ⟨X,v,index,D,price,hp,hw,hx,hb,hg,hi,hc,ht⟩ := h
  unfold Earns at hc
  choose q hq hcost using hc
  let R := fun i => line n us (r i)
  let idx (i : I) : C.Piece ≃ Fin (R i).2.length :=
    index.trans (finCongr (by simp [R,line]))
  have he (i : I) (k : C.Piece) : (R i).2.get (idx i k) = offer n (r i) (us.get (index k)) := by
    unfold R line
    dsimp only
    rw [List.get_eq_getElem,List.getElem_map]
    rfl
  refine Supported.by_member (base:=v) (h:=X.level) weight R (part C.packing) fiber idx
    (fun i k => q k i) price hp hw hr (fun i => (hx i).1) (fun _ _ => mem_fiber)
    ?_ ?_ hcost ht
  · intro i k
    rw [he]
    exact fit (hi k) X (hb i) (hg i)
  intro i k
  rw [he]
  exact hq k i

end Poly.Weave
