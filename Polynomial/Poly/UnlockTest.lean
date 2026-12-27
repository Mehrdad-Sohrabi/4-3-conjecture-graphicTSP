import Poly.UnlockRender

/-! # Polynomial predicate for *actual* strict tables.
The algorithm verifies the two spanning multigraphs before accepting
any choice of deleted labels or any exceptional triangle guesses. -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Gap Finset

def positive (n : ℕ) (B : Rows) :=
  (List.range n).map fun i => (List.range n).filter fun j => decide (0 < matrixEntry B i j)

def connected (n : ℕ) (B : Rows) :=
  (List.range n).all fun i => (List.range n).all fun j => (reach (positive n B) i).contains j

def check (A B : Rows) :=
  (List.range A.length).all fun i => (List.range A.length).all fun j =>
    matrixEntry B i j == matrixEntry B j i && ((row A i).contains j || matrixEntry B i j == 0)

def mass (n : ℕ) (B : Rows) (i : ℕ) :=
  ((List.range n).map fun j => matrixEntry B i j).sum

def total (n : ℕ) (B : Rows) :=
  ((List.range n).map fun i => mass n B i).sum

def evenB (n : ℕ) (B : Rows) :=
  (List.range n).all fun i => decide (mass n B i % 2 = 1) == false

def oddB (r : Route) (B : Rows) :=
  (List.range r.1.length).all fun i =>
    decide (mass r.1.length B i % 2 = 1) == (i == r.2.1 || i == r.2.2)

def test (r : Route) (z : Trim.Pair) :=
  let n := r.1.length
  (check r.1 z.1 && evenB n z.1 && connected n z.1) &&
  (check r.1 z.2 && oddB r z.2 && connected n z.2) &&
    decide (total n z.1 + 2 * total n z.2 + 12 ≤ 8 * n)

variable {n : ℕ} {A B : Rows} {G : SimpleGraph (Fin n)} {p q : Fin n} {z : Trim.Pair}

theorem alln (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i.val = true := by
  simp only [List.all_eq_true,List.mem_range]
  exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem sumn (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem positive_iff (i j : Fin n) :
    j.val ∈ row (positive n B) i.val ↔ 0 < tourMatrix n B i j := by
  simp only [positive,row_range,List.mem_filter,List.mem_range,j.isLt,true_and,
    decide_eq_true_eq,tourMatrix]

theorem reached (i : Fin n) : i.val ∈ reach (positive n B) i.val := by
  apply closed _ (.inl rfl)
  simp [positive]

theorem connected_iff : connected n B = true ↔
    ∀ S, S.Nonempty → S ≠ univ → 0 < Gap.cut (tourMatrix n B) S := by
  simp only [connected,alln,List.contains_iff_mem]
  constructor
  · rintro h S ⟨i,hi⟩ hs
    by_contra! he
    have hx (x y) (hx : x ∈ S) (hy : 0 < tourMatrix n B x y) : y ∈ S := by
      by_contra hn
      have h₁ := single_le_sum (f:=fun y => tourMatrix n B x y) (fun _ _ => Nat.zero_le _)
        (mem_compl.mpr hn : y ∈ Sᶜ)
      have h₂ := single_le_sum (f:=fun x => ∑ y ∈ Sᶜ, tourMatrix n B x y)
        (fun _ _ => Nat.zero_le _) hx
      exact (not_lt.mpr he) ((hy.trans_le h₁).trans_le h₂)
    apply hs
    apply eq_univ_of_forall
    intro j
    have ho := sound (p:=((positive n B,i.val),List.range (positive n B).length))
      (fun k => ∃ l ∈ S, l.val = k) (fun _ _ h => ⟨i,hi,h.symm⟩)
      (by
        rintro a ha _ ⟨x,hx',rfl⟩ hm
        have hl : a < n := by simpa [positive] using ha
        exact ⟨⟨a,hl⟩,hx x _ hx' ((positive_iff _ _).mp hm),rfl⟩) _ (h i j)
    simpa [Fin.val_inj] using ho
  intro h i j
  let S := univ.filter fun v : Fin n => v.val ∈ reach (positive n B) i.val
  by_contra hn
  have he := h S ⟨i,mem_filter.mpr ⟨mem_univ _,reached i⟩⟩
    (fun hs => hn (mem_filter.mp (hs.symm ▸ mem_univ j : j ∈ S)).2)
  apply he.ne'
  refine sum_eq_zero (fun x hx => sum_eq_zero fun y hy => ?_)
  by_contra hz
  apply mem_compl.mp hy
  exact mem_filter.mpr ⟨mem_univ _,closed (by simp [positive])
    (.inr ⟨x.val,(mem_filter.mp hx).2,(positive_iff _ _).mpr (Nat.pos_of_ne_zero hz)⟩)⟩

theorem check_iff (ha : Codes A G) : check A B = true ↔
    (∀ i j, tourMatrix n B i j = tourMatrix n B j i) ∧
    (∀ i j, ¬ G.Adj i j → tourMatrix n B i j = 0) := by
  simp only [check,ha.1,alln,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    beq_iff_eq,ha.2,tourMatrix]
  exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j he => (h i j).2.resolve_left he⟩,
    fun h i j => ⟨h.1 i j,or_iff_not_imp_left.mpr (h.2 i j)⟩⟩

theorem mass_eq (B : Rows) (i : Fin n) : mass n B i.val = Gap.deg (tourMatrix n B) i := by
  rw [mass,sumn];rfl

theorem total_eq (n : ℕ) (B : Rows) :
    (total n B : ℝ) = 2 * Gap.length (tourMatrix n B) := by
  simp only [total,sumn,mass_eq,Gap.length]
  ring

theorem even_iff : evenB n B = true ↔ ∀ i, Even (Gap.deg (tourMatrix n B) i) := by
  simp only [evenB,alln,beq_iff_eq,decide_eq_false_iff_not,mass_eq,Nat.even_iff]
  apply forall_congr'; intro i;omega

theorem test_iff (ha : Codes A G) :
    test (A,p.val,q.val) z = true ↔ Good G p q z := by
  have ho : oddB (A,p.val,q.val) z.2 = true ↔
      ∀ i, Odd (Gap.deg (tourMatrix n z.2) i) ↔ i = p ∨ i = q := by
    simp only [oddB,ha.1,alln,beq_iff_eq,mass_eq,Nat.odd_iff]
    apply forall_congr'; intro i
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,Fin.val_inj,Fin.val_inj]
  have ht : total n z.1 + 2 * total n z.2 + 12 ≤ 8*n ↔
      Gap.length (tourMatrix n z.1) + 2*Gap.length (tourMatrix n z.2) + (↑(6:ℕ):ℝ) ≤ 4*n := by
    have h₁ := total_eq n z.1
    have h₂ := total_eq n z.2
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  simp only [test,ha.1,Bool.and_eq_true,check_iff ha,even_iff,ho,connected_iff,decide_eq_true_eq,ht]
  constructor
  · rintro ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,⟨⟨⟨h₅,h₆⟩,h₇⟩,h₈⟩⟩,h₉⟩
    exact ⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩,h₉⟩
  rintro ⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩,h₉⟩
  exact ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,⟨⟨⟨h₅,h₆⟩,h₇⟩,h₈⟩⟩,h₉⟩

end Poly.Unlock
