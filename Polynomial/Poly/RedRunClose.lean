import Poly.RedRunCompute

namespace Poly.Layout.Physical
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open Poly.Weave Poly.Unlock Poly.Layout.Dispatch Poly.Unlock.Seam Gap Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {m : V → V → ℕ} {n : ℕ} {A : Rows}

def closeEdge (m : V → V → ℕ) (a b : V) (i j : V) : ℕ :=
  m i j + (if j = b then if i = a then 1 else 0 else 0) +
    (if j = a then if i = b then 1 else 0 else 0)

theorem close_edge (ha : G.Adj a b) (hm : OpenTour G a b m) :
    Tour G (closeEdge m a b) ∧ Gap.length (closeEdge m a b) = Gap.length m + 1 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j
    unfold closeEdge
    rw [hm.symm i j]
    split_ifs <;> omega
  · intro i j hij
    have := ha.symm
    unfold closeEdge
    rw [hm.supp i j hij]
    split_ifs <;> grind
  · intro i
    have hd : Gap.deg (closeEdge m a b) i =
        Gap.deg m i + (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      simp [Gap.deg,closeEdge,sum_add_distrib]
    rw [hd,Nat.even_iff]
    have hi := hm.odd i
    have hn := ha.ne
    rw [Nat.odd_iff] at hi
    split_ifs <;> grind
  · intro S hs he
    apply lt_of_lt_of_le (hm.conn S hs he)
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by unfold closeEdge; omega
  simp [Gap.length,Gap.deg,closeEdge,sum_add_distrib]
  ring

theorem redJoin_read (e : Fin n ≃ V) (h : A.length = n) (B : Rows) :
    back e (redJoin ((A,coords e a,coords e b),B)) = closeEdge (back e B) a b := by
  funext i j
  simp [back,tourMatrix,matrixEntry,redJoin,h,closeEdge,coords,Fin.val_inj]

theorem redPair_answer (e : Fin n ≃ V) (hA : Codes A (G.comap e))
    (ha : G.Adj a b) (hh : Bud.Supplied G a b) :
    let B := redPair (A,coords e a,coords e b)
    ∃ T, (T = B.1 ∨ T = B.2) ∧ Tour G (back e T) ∧
      3 * Gap.length (back e T) ≤ 4 * (Fintype.card V : ℝ) - 4 := by
  obtain ⟨hc,ho,hl⟩ := hh e hA
  have ht := close_edge ha ho
  dsimp only [redPair]
  by_cases hs : 3 * Gap.length (back e (Bud.solve (A,coords e a,coords e b)).1) ≤
      4 * (Fintype.card V : ℝ) - 4
  · exact ⟨_,.inl rfl,hc,hs⟩
  refine ⟨_,.inr rfl,?_⟩
  rw [redJoin_read e hA.1]
  exact ⟨ht.1,by rw [ht.2]; linarith⟩

end Poly.Layout.Physical
