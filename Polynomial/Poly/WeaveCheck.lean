import Poly.WeaveReach

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}

theorem degree_eq (i : Fin n) : degree n t i.val = deg (tourMatrix n t) i := by
  rw [degree,Poly.Matching.Batch.tabulate,List.sum_ofFn]
  rfl

theorem cost (n : ℕ) (t : Rows) :
    Gap.length (tourMatrix n t) = (score n t : ℝ) / 2 := by
  simp only [score,Poly.Matching.Batch.tabulate,List.sum_ofFn,degree_eq,Gap.length]

structure Fits (G : SimpleGraph (Fin n)) (base : Fin n) (h : Fin n → ℕ)
    (p : Common) (S : Finset (Fin n)) (s : List ℕ) : Prop where
  names : Trim.Valid n s
  set : elems n s = S
  root : p.1 = base.val
  ranks : ∀ i : Fin n, p.2.1.getD i.val 0 = h i
  same : ∀ i ∈ S, ∀ j ∈ S, h i = h j

structure Feasible (G : SimpleGraph (Fin n)) (base : Fin n) (h : Fin n → ℕ)
    (S : Finset (Fin n)) (b : Fin n → ℕ) (m : Fin n → Fin n → ℕ) : Prop where
  symm : ∀ i j, m i j = m j i
  host : ∀ i j, ¬ G.Adj i j → m i j = 0
  parity : ∀ i, Even (deg m i + b i)
  out : Escape S base h m

abbrev load (n : ℕ) (p : Common) (s : List ℕ) (i : Fin n) := due p.2.2 s i.val

theorem range_all {f : ℕ → Bool} :
    (List.range n).all f ↔ ∀ i : Fin n, f i.val = true := by
  rw [List.all_eq_true]
  exact ⟨fun hm i => hm _ (List.mem_range.mpr i.isLt),
    fun hm i hi => hm ⟨i,List.mem_range.mp hi⟩⟩

theorem valid_iff (ha : Codes A G) (hf : Fits G base h p S s) :
    valid ((A,p),s) t ↔ Feasible G base h S (load n p s) (tourMatrix n t) := by
  simp only [valid,ha.1,Bool.and_eq_true,range_all,values,beq_iff_eq,Bool.or_eq_true,
    List.contains_iff_mem,ha.2,degree_eq,decide_eq_true_eq,← Nat.even_iff,
    reaches hf.same hf.names hf.set hf.root hf.ranks]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨fun i j => ((hv i).1 j).1,
      fun i j h => (((hv i).1 j).2).resolve_right h,fun i => (hv i).2,he⟩
  intro H
  exact ⟨fun i => ⟨fun j => ⟨H.symm i j,or_iff_not_imp_right.mpr (H.host i j)⟩,H.parity i⟩,H.out⟩

def Eligible (G : SimpleGraph (Fin n)) (base : Fin n) (h : Fin n → ℕ) (p : Common)
    (S : Finset (Fin n)) (o : Offer) (q : ℝ) :=
  ∃ t ∈ o.2, Feasible G base h S (load n p o.1) (tourMatrix n t) ∧
      3 * Gap.length (tourMatrix n t) ≤ q

theorem best_of {o : Offer} {q : ℝ} (ha : Codes A G)
    (hf : Fits G base h p S o.1) (ho : Eligible G base h p S o q) :
    let m := tourMatrix n (best (A,p) o)
    Feasible G base h S (load n p o.1) m ∧ 3 * Gap.length m ≤ q := by
  obtain ⟨t,ht,he,hc⟩ := ho
  let l := o.2.filter (valid ((A,p),o.1))
  have hm : t ∈ l := List.mem_filter.mpr ⟨ht,(valid_iff ha hf).mpr he⟩
  obtain ⟨y,hy⟩ := exists_argminBy (key:=score A.length) (List.ne_nil_of_mem hm)
  have hmin := argminBy_le hy hm
  rw [ha.1] at hmin
  have hbe : best (A,p) o = y := by
    change (argminBy (score A.length) l).getD [] = y
    rw [hy];rfl
  rw [hbe]
  refine ⟨(valid_iff ha hf).mp (List.mem_filter.mp (argminBy_mem hy)).2,le_trans ?_ hc⟩
  rw [cost,cost]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmin)
    (by norm_num)) (by norm_num)

end Poly.Weave
