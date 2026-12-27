import Poly.WeaveLoad
import Poly.WeaveResult

/-! # Applying existing local account and fare theorems -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Gap.Ear Gap.Contraction Gap.Labelled
variable {M : SimpleGraph (Fin n)} {X : Wiring M G} {k : Member M}
  {D : ↥X.labels → Bool} {B : X.Wire → Bool}
open Gap.Accounts Gap.Source

variable {C : Cover G} {I : Type} [Fintype I]

theorem Eligible.local_mean {o : Offer} {q : ℝ}
    (hx : Tracks X D p.2.2) (hs : elems n o.1 = fiber k)
    {R : Finset (Fin n)} (hr : R ⊆ {base})
    (w : I → ℝ) (m : I → Fin n → Fin n → ℕ) (b : I → X.Wire → Bool)
    (hp : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hb : ∀ i d, b i (.inr d) = D d)
    (he : ∀ i v, v ∈ fiber k → Even (chosen X.a X.b (b i) v))
    (hl : ∀ i, Local G X.a X.b (fiber k) R X.level (b i) (m i))
    (hm : ∀ i, ∃ t ∈ o.2, tourMatrix n t = m i)
    (hc : ∑ i, w i * (3 * Gap.length (m i)) ≤ q) :
    Eligible G base X.level p (fiber k) o q := by
  choose t ht heq using hm
  refine average w t hp hw ht ?_ ?_
  · intro i
    rw [heq]
    exact feasible_of_local hx hs (hb i) (he i) hr (hl i)
  simpa only [heq] using hc

theorem Supported.by_member {K : Type} [Fintype K] {rs : List Row}
    (w : I → ℝ) (r : I → Row) (owner : Fin n → K) (cells : K → Finset (Fin n))
    (idx : ∀ i, K ≃ Fin (r i).2.length)
    (q : I → K → ℝ) (budget : K → ℝ)
    (hp : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hr : ∀ i, r i ∈ rs) (hd : ∀ i, ∀ e ∈ (r i).1.2.2, e.1 < n)
    (ho : ∀ i k, i ∈ cells k ↔ owner i = k)
    (hf : ∀ i k, Fits G base h (r i).1 (cells k) ((r i).2.get (idx i k)).1)
    (he : ∀ i k, Eligible G base h (r i).1 (cells k) ((r i).2.get (idx i k)) (q i k))
    (hc : ∀ k, ∑ i, w i * q i k ≤ budget k)
    (ht : ∑ k, budget k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect) :
    Supported C rs := by
  refine ⟨I,inferInstance,w,r,fun i => ∑ k, q i k,hp,hw,hr,
    fun i => ⟨hd i,K,inferInstance,owner,cells,base,h,idx i,q i,ho,hf i,he i,le_rfl⟩,?_⟩
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun k _ => hc k).trans ht

theorem Supported.of_accounts {rs : List Row}
    (X : Wiring C.packing G) (r : I → Row) (w : I → ℝ)
    (D : I → ↥X.labels → Bool) (b : C.Piece → I → X.Wire → Bool)
    (m : I → C.Piece → Fin n → Fin n → ℕ)
    (R : C.Piece → Finset (Fin n)) (price : C.Piece → ℝ)
    (idx : ∀ i, C.Piece ≃ Fin (r i).2.length)
    (hp : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hr : ∀ i, r i ∈ rs) (hx : ∀ i, Tracks X (D i) (r i).1.2.2)
    (hf : ∀ i k, Fits G base X.level (r i).1 (fiber k) ((r i).2.get (idx i k)).1)
    (hroot : ∀ k, R k ⊆ {base})
    (hb : ∀ k i d, b k i (.inr d) = D i d)
    (he : ∀ k i v, v ∈ fiber k → Even (chosen X.a X.b (b k i) v))
    (hl : ∀ k i, Local G X.a X.b (fiber k) (R k) X.level (b k i) (m i k))
    (hm : ∀ i k, ∃ t ∈ ((r i).2.get (idx i k)).2, tourMatrix n t = m i k)
    (hc : ∀ k, ∑ i, w i * (3 * Gap.length (m i k)) ≤ price k)
    (ht : ∑ k, price k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect) :
    Supported C rs := by
  refine by_member w r (part C.packing) fiber idx (fun i k => 3 * Gap.length (m i k))
    price hp hw hr (fun i => (hx i).1) (fun _ _ => mem_fiber) hf ?_ hc ht
  intro i k
  obtain ⟨t,ht,heq⟩ := hm i k
  refine ⟨t,ht,?_⟩
  rw [heq]
  exact ⟨feasible_of_local (hx i) (hf i k).set (hb k i) (he k i) (hroot k) (hl k i),le_rfl⟩

end Poly.Weave
