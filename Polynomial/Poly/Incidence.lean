import Gap.Common

/-! # From the matrix representation to labelled edges
A simple graph is given with an enumeration of its undirected edges.
The tour matrix can then be read in one pass over these labels. The
proof here is independent of the ordering used for graph input.
-/
namespace Poly
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}

structure Edges (G : SimpleGraph V) (E : Type) where
  a : E → V
  b : E → V
  valid : ∀ e, G.Adj (a e) (b e)
  unique : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f
  full : ∀ i j, G.Adj i j → ∃ e, (a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)

namespace Edges
variable (L : Edges G E) {t : V → V → ℕ}

def mult (t : V → V → ℕ) (e : E) : ℕ := t (L.a e) (L.b e)

def other (v : V) (e : E) := if L.a e = v then L.b e else L.a e

omit [Fintype V] [Fintype E] in
lemma ends {e : E} {v : V} (h : L.a e = v ∨ L.b e = v) :
    (L.a e = v ∧ L.b e = L.other v e) ∨ (L.a e = L.other v e ∧ L.b e = v) := by
  unfold other
  split <;> simp_all

theorem degree (ht : Gap.Tour G t) (i : V) :
    (∑ e, if L.a e = i ∨ L.b e = i then L.mult t e else 0) = Gap.deg t i := by
  classical
  rw [← sum_filter]
  trans ∑ j ∈ univ.filter (G.Adj i), t i j
  · refine sum_bij (fun e _ => L.other i e) ?_ ?_ ?_ ?_
    · intro e he
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases L.ends (mem_filter.mp he).2 with ⟨h,k⟩|⟨h,k⟩
      · rw [← k, ← h]
        exact L.valid e
      · rw [← h, ← k]
        exact (L.valid e).symm
    · intro e he f hf heq
      apply L.unique
      have h := L.ends (mem_filter.mp he).2
      have k := L.ends (mem_filter.mp hf).2
      grind
    · intro j hj
      obtain ⟨e,h⟩ := L.full i j (mem_filter.mp hj).2
      refine ⟨e, mem_filter.mpr ⟨mem_univ _, by tauto⟩, ?_⟩
      have ne := (mem_filter.mp hj).2.ne
      unfold other
      grind
    · intro e he
      change t (L.a e) (L.b e) = t i (L.other i e)
      rcases L.ends (mem_filter.mp he).2 with ⟨h,k⟩|⟨h,k⟩
      · rw [h,k]
      · rw [k,h,ht.symm]
  · exact sum_subset (filter_subset _ _) (fun j _ h => ht.supp _ _
      (fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)))

theorem size (ht : Gap.Tour G t) :
    (↑(∑ e, L.mult t e) : ℝ) = Gap.length t := by
  have hh : (∑ i, Gap.deg t i) = 2 * ∑ e, L.mult t e := by
    simp_rw [← L.degree ht]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro e _
    have ne := (L.valid e).ne
    have h (i : V) : (if L.a e = i ∨ L.b e = i then L.mult t e else 0) =
        (if L.a e = i then L.mult t e else 0) + (if L.b e = i then L.mult t e else 0) := by
      split_ifs <;> grind
    simp_rw [h]
    simp [sum_add_distrib,two_mul]
  unfold Gap.length
  rw [hh]
  push_cast
  ring

omit [Fintype E] in
/-- Any equivalence relation containing the positive labelled edges
identifies all vertices. This proves connectivity for the Euler routine. -/
theorem connected (ht : Gap.Tour G t) {R : V → V → Prop} (hr : Equivalence R)
    (step : ∀ e, 0 < L.mult t e → R (L.a e) (L.b e)) (u v : V) : R u v := by
  classical
  by_contra hv
  let S := univ.filter (R u)
  have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _,hr.refl _⟩
  have hn : S ≠ univ := fun he => hv (mem_filter.mp (show v ∈ S by simp [he])).2
  apply (ht.conn S ⟨_,hu⟩ hn).ne'
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  by_contra hij
  have ha : G.Adj i j := Classical.byContradiction fun h => hij (ht.supp i j h)
  obtain ⟨e,h⟩ := L.full i j ha
  apply mem_compl.mp hj
  refine mem_filter.mpr ⟨mem_univ _, hr.trans (mem_filter.mp hi).2 ?_⟩
  have hs := step e
  unfold mult at hs
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at hs
    exact hs (Nat.pos_of_ne_zero hij)
  · rw [a,b,ht.symm j i] at hs
    exact hr.symm (hs (Nat.pos_of_ne_zero hij))

end Edges
end Poly
