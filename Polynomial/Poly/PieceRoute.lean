import Poly.ListRoute

/-! # From local responses on the actual output rows to the walk
Each row of the computation contains one matrix per member, in any order.
The algorithm performs the summation, minimization and walk construction.
The common exterior bits and the law only certify the actual rows. -/
namespace Poly.Block.Pieces
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Turing.MultiTapeTM
open ComputableInPolyTime Finset
open Poly.Block.Matrix

abbrev Batch := List (List Trim.Rows)
abbrev Generate := Instance → Batch
abbrev encBatch := encList encTables

def add (n : ℕ) (ts : List Trim.Rows) : Trim.Rows :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (ts.map fun t => matrixEntry t i j).sum

def build (f : Generate) (x : Instance) : List Trim.Rows :=
  (f x).map (add (numVerts x.1))

variable {f : Generate}

theorem add_time : ComputableInPolyTime (fun p : ℕ × List Trim.Rows => add p.1 p.2)
    (encPair encUnary encTables) Trim.ER := by
  unfold add matrixEntry encTables Trim.ER Trim.EL
  polytime

theorem build_time (hf : ComputableInPolyTime f encInstance encBatch) :
    ComputableInPolyTime (build f) encInstance encTables :=
  mapWithInput (f:=fun x : Instance => add (numVerts x.1)) hf
    (add_time.comp ((numVerts_polytime.comp (fst encInstance encTables).fst').prod (snd _ _)))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {K : Type} [Fintype K]

theorem sum_eq (ts : List Trim.Rows) (p : K ≃ Fin ts.length) :
    tourMatrix n (add n ts) =
      Gap.Assembly.total (fun k => tourMatrix n (ts.get (p k))) := by
  funext i j
  have h : List.ofFn (fun k => matrixEntry (ts.get k) i.val j.val) =
      ts.map (fun t => matrixEntry t i.val j.val) := by
    refine List.ext_getElem (by simp) fun k hk hl => ?_
    simp
  have hh := congrArg List.sum h
  rw [List.sum_ofFn] at hh
  refine Eq.trans ?_ (p.sum_comp (fun k => matrixEntry (ts.get k) i.val j.val)).symm
  rw [hh]
  simp [tourMatrix,add,matrixEntry,i.isLt, j.isLt]

open Gap Gap.Ear Gap.Contraction Gap.Accounts Gap.Source
open scoped Classical

def LocalRows (C : Cover G) (ys : Batch) : Prop :=
  ∃ (X : Wiring C.packing G) (v : Fin n) (root : C.Piece → Finset (Fin n))
    (price : C.Piece → ℝ)
    (idx : ∀ i : Fin ys.length, C.Piece ≃ Fin (ys.get i).length)
    (w : Fin ys.length → ℝ) (D : Fin ys.length → ↥X.labels → Bool)
    (B : C.Piece → Fin ys.length → X.Wire → Bool),
    let M := fun i k => tourMatrix n ((ys.get i).get (idx i k))
    (∀ k, root k ⊆ {v}) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ k i d, B k i (.inr d) = D i d) ∧
    (∀ k i u, u ∈ fiber k → Even (chosen X.a X.b (B k i) u)) ∧
    (∀ k i, Local G X.a X.b (fiber k) (root k) X.level (B k i) (M i k)) ∧
    (∀ k, ∑ i, w i * (3 * Gap.length (M i k)) ≤ price k) ∧
    ∑ k, price k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect

def ValidRows (f : Generate) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
    ∀ C : Cover G, ∀ d, Trim.Recorded d C → LocalRows C (f (graphInput G,d))

theorem valid (h : ValidRows f) : MeanValid (build f) := by
  intro n G hg hn C d hd
  let ys := f (graphInput G,d)
  have hw : LocalRows C ys := h hg hn C d hd
  obtain ⟨X,v,root,price,idx,w,D,B,hr,hpos,hprob,ha,he,hm,hp,ht⟩ := hw
  let M := fun i k => tourMatrix n ((ys.get i).get (idx i k))
  let m := fun i => add n (ys.get i)
  have eq (i : Fin ys.length) : tourMatrix n (m i) = Assembly.total (M i) :=
    sum_eq (ys.get i) (idx i)
  have hall : build f (graphInput G,d) = ys.map (add n) := by
    simp [build,ys]
  constructor
  · intro t ht'
    rw [hall] at ht'
    obtain ⟨ts,hts,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hts
    change Tour G (tourMatrix n (m i))
    rw [eq]
    exact Accounts.combine (owner:=part C.packing) (fun _ _ => mem_fiber) hr
      (fun k _ hx _ hy => X.level_eq k hx hy) (X.union_even ha he i) (M i)
      (fun k => X.union_local (hm k i))
  refine ⟨Fin ys.length,inferInstance,w,m,hpos,hprob,?_,?_⟩
  · intro i
    rw [hall]
    exact List.mem_map.mpr ⟨_,List.get_mem ys i,rfl⟩
  calc
    _ = ∑ k, ∑ i, w i * (3 * Gap.length (M i k)) := by
      simp only [eq,Assembly.sum_length,mul_sum]
      exact sum_comm
    _ ≤ ∑ k, price k := sum_le_sum fun k _ => hp k
    _ ≤ _ := ht

theorem piece_reduction (hf : ComputableInPolyTime f encInstance encBatch)
    (h : ValidRows f) : Solves (tour (Matrix.select (build f))) :=
  list_reduction (build_time hf) (valid h)

open Gap.Ear.Wiring

/-- A convenient sufficient condition on the last field in LocalRows.
A paid family may pool its savings, even when some members individually
exceed their ordinary base prices. -/
theorem sum_budget {C : Cover G} (r : C.Piece) (S : Finset C.Piece)
    (hr : r ∉ S) (price : C.Piece → ℝ)
    (hs : ∑ k ∈ S, price k ≤ ∑ k ∈ S, base k)
    (ht : ∀ k ∉ S, price k ≤ base k + 2 * C.allowance k - if k = r then (4 : ℝ) else 0) :
    ∑ k, price k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect := by
  let lim (k : C.Piece) := base k + 2 * C.allowance k - if k = r then (4 : ℝ) else 0
  have hpaid : ∑ k ∈ S, price k ≤ ∑ k ∈ S, lim k := by
    apply hs.trans
    refine sum_le_sum fun k hk => ?_
    have he : k ≠ r := ne_of_mem_of_not_mem hk hr
    simp [lim,he]
  have haux : ∑ k ∈ Sᶜ, price k ≤ ∑ k ∈ Sᶜ, lim k :=
    sum_le_sum fun k hk => ht k (mem_compl.mp hk)
  have ha : ∑ k : C.Piece, C.allowance k = C.defect := by
    convert C.total_allowance using 2
    ext x; simp
  have hb : ∑ k : C.Piece, base k = 4 * (n : ℝ) := by
    simp only [Wiring.base,← mul_sum,← Nat.cast_sum,fiber,card_filter]
    rw [sum_comm]
    simp
  have heq : ∑ k, lim k = 4 * (n:ℝ) + 2 * C.defect - 4 := by
    simp only [lim,sum_sub_distrib,sum_add_distrib,hb,← mul_sum,← Nat.cast_sum,ha,
      sum_ite_eq',mem_univ,ite_true]
  have h := add_le_add hpaid haux
  rw [sum_add_sum_compl,sum_add_sum_compl,heq] at h
  linarith

end Poly.Block.Pieces
