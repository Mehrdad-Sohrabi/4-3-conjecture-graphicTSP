import Poly.UnlockPatchesRoute

/-! # The two strict savings add, even with correlated states -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

variable {L K : List ℕ} {B D : Trim.Pair} {I : Type} [Fintype I]
    (s : Ticket f G A S u v L B) (t : Ticket f G A T a b K D)

def Earning (w : I → ℝ) (p : I → Bool) : Prop :=
  (∑ i, if p i then w i else 0) = 2/3

/-- Only the exterior has to be supplied. Internal edge costs, internal
cuts and the choice of the actual matrices are handled by the solver. -/
structure Schedule (f : Fin n ≃ V) (G : SimpleGraph V) (x y : V)
    (u v : ↥S) (a b : ↥T) (pool : List Rows) (w : I → ℝ)
    (M : I → Rows) (p q d : I → Bool) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  unit : (∑ i, w i) = 1
  left : Earning w p
  right : Earning w q
  target : Earning w d
  printed : ∀ i, M i ∈ pool
  sound : ∀ i, Exterior G S T (back f (M i))
  parity : ∀ i z, Odd (deg (back f (M i)) z + charge u v (p i) z + charge a b (q i) z) ↔
    d i = true ∧ (z = x ∨ z = y)
  price : (∑ i, w i * (3 * Gap.length (back f (M i)))) ≤
    4 * ((Fintype.card V : ℝ) - S.card - T.card) + 6

variable {x y : V} {pool : List Rows} {w : I → ℝ} {M : I → Rows} {p q d : I → Bool}
include s t

theorem cost (hA : Codes A (G.comap f)) (h : Schedule f G x y u v a b pool w M p q d) :
    (∑ i, w i * (3 * Gap.length (back f (row A (M i) L K B D (p i) (q i))))) + 6 ≤
      4 * (Fintype.card V : ℝ) := by
  simp only [read s t hA, size, mul_add, sum_add_distrib]
  linarith only [s.price h.unit p h.left,t.price h.unit q h.right,h.price]

theorem select_pair (hA : Codes A (G.comap f))
    (h : Schedule f G x y u v a b pool w M p q d) :
    ∃ c o : I, Table f G x y
      (row A (M c) L K B D (p c) (q c), row A (M o) L K B D (p o) (q o)) := by
  let out (i : I) := row A (M i) L K B D (p i) (q i)
  obtain ⟨c,o,hc,ho,hl⟩ := Terminal.best_states w d (fun i => Gap.length (back f (out i)))
    h.nonneg h.unit h.target
  have H (i : I) : Physical G (back f (out i)) ∧ ∀ z, Odd (deg (back f (out i)) z) ↔
      d i = true ∧ (z = x ∨ z = y) := by
    obtain ⟨h₁,h₂⟩ := route s t hA (M i) (p i) (q i) (h.sound i)
    exact ⟨h₁,fun z => (h₂ z).trans (h.parity i z)⟩
  obtain ⟨rc,pc⟩ := H c
  obtain ⟨ro,po⟩ := H o
  refine ⟨c,o,⟨rc.symm,rc.supp,?_,rc.conn⟩,⟨ro.symm,ro.supp,?_,ro.conn⟩,?_⟩
  · intro z
    apply Nat.not_odd_iff_even.mp
    exact fun hz => Bool.false_ne_true (hc.symm.trans ((pc z).mp hz).1)
  · intro z
    simpa only [ho,true_and] using po z
  exact (add_le_add_left hl 6).trans (cost s t hA h)

end Poly.Unlock.Patches
