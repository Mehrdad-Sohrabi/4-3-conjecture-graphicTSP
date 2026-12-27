import Poly.WeavePhysical
import Poly.WeaveParity

/-! # Local conditional means suffice

Neither the laws used to obtain the offered matrices nor their weights are
machine inputs. In particular every member can have its own support, with
its own number of alternatives, for each shared exterior row.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}

theorem Eligible.average {o : Offer} {q : ℝ}
    {I : Type} [Fintype I] (w : I → ℝ) (m : I → Rows)
    (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ i, m i ∈ o.2)
    (hf : ∀ i, Feasible G base h S (load n p o.1) (tourMatrix n (m i)))
    (hc : ∑ i, w i * (3 * Gap.length (tourMatrix n (m i))) ≤ q) :
    Eligible G base h p S o q := by
  have hn : (univ : Finset I).Nonempty := by
    by_contra! he
    simp [he] at hs
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => 3 * Gap.length (tourMatrix n (m j))) hn
  refine ⟨_,hm i,hf i,le_trans ?_ hc⟩
  have htt := sum_le_sum (s:=univ) fun j hj =>
    mul_le_mul_of_nonneg_left (hi j hj) (hp j)
  rwa [← sum_mul,hs,one_mul] at htt

def Charged (G : SimpleGraph (Fin n)) (r : Row) (q : ℝ) :=
  (∀ e ∈ r.1.2.2, e.1 < n) ∧
    ∃ (K : Type) (_ : Fintype K) (owner : Fin n → K) (cells : K → Finset (Fin n))
      (root : Fin n) (rank : Fin n → ℕ) (idx : K ≃ Fin r.2.length) (c : K → ℝ),
    (∀ i k, i ∈ cells k ↔ owner i = k) ∧
    (∀ k, Fits G root rank r.1 (cells k) (r.2.get (idx k)).1) ∧
    (∀ k, Eligible G root rank r.1 (cells k) (r.2.get (idx k)) (c k)) ∧
    ∑ k, c k ≤ q

theorem Charged.correct {r : Row} {q : ℝ} (hc : Charged G r q) :
    Gap.Tour G (matrix G r) ∧ 3 * Gap.length (matrix G r) ≤ q := by
  obtain ⟨hd,K,inst,owner,cells,root,rank,idx,c,ho,hf,he,ht⟩ := hc
  rw [as_total r idx]
  have hb (k) := best_of (hostRows_codes G) (hf k) (he k)
  constructor
  · exact glue (lists:=fun k => (r.2.get (idx k)).1) (p:=r.1)
      (base:=root) (h:=rank) ho (fun k => (hf k).same) (fun k => (hf k).set) hd
      (fun k => (hb k).1)
  rw [Assembly.sum_length,mul_sum]
  exact (sum_le_sum (fun k _ => (hb k).2)).trans ht

/-- Any indexed common law is allowed. It may omit malformed rows and
repeat rows with different witnesses or prices. -/
def Supported (C : Cover G) (rs : List Row) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (r : I → Row) (q : I → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, r i ∈ rs) ∧
    (∀ i, Charged G (r i) (q i)) ∧
    ∑ i, w i * q i ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect

theorem Supported.bounds {C : Cover G} {rs : List Row} (h : Supported C rs) :
    Bounds C (rs.map (emit (graphInput G))) := by
  obtain ⟨I,inst,w,r,q,hp,hs,hm,hc,hcost⟩ := h
  refine ⟨I,inst,w,fun i => matrix G (r i),hp,hs,fun i => (hc i).correct.1,
    fun i => emitted (List.mem_map.mpr ⟨_,hm i,rfl⟩),le_trans ?_ hcost⟩
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i).correct.2 (hp i))

end Poly.Weave
