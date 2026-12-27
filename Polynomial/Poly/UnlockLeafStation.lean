import Poly.UnlockLeafTerminal

/-! # Register the computed residual table for every exterior sample -/
namespace Poly.Unlock.Register
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM
open Poly.Trim Poly.Block Poly.Weave Poly.Coupling.Physical Poly.Unlock.Seam
open Gap Finset
open scoped Classical

variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Common} {u : Station} {base : Fin n} {level : Fin n → ℕ}
    {s t : ↥S} {A : Rows} (z : Inside G S u.1.1)

theorem residual_machine :
    RunsInPolyTime (encPair ER Weave.ES) Weave.ES (enrichBy Bud.solve) :=
  runsInPolyTime_of_computableInPolyTime (enrich_by_time Bud.solve_time)

theorem leaf_answer (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (h : Bud.Supplied (Blocks.part M S) s t) :
    Table (numbering z) (Blocks.part M S) s t (Bud.solve (question (A,u))) := by
  have hz : Codes A (M.comap (Equiv.refl (Fin n))) := hA
  have hc := (locate_station z).codes hz
  have he : pos u.1.1.verts (u.1.2.1,u.1.2.2.1) =
      (coords (numbering z) s,coords (numbering z) t) := by
    rw [hs,ht];exact pos_eq (locate_station z) s t
  simp only [question,he]
  exact h (numbering z) hc

variable {I : Type} [Fintype I] {weight : I → ℝ} {r : I → Common}

theorem earns_leaf (hz : ∀ i, Permitted G S base level (r i) u)
    (hf : Full z M) (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (hne : s ≠ t) (h : Bud.Supplied (Blocks.part M S) s t)
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (hm : (∑ i, if state i then weight i else 0) = 2 / 3)
    (hp : ∀ i, ∀ v ∈ S, Even (twoNeed u (state i) v.val + exitsAt (r i).2.2 v.val))
    {b : ℝ} (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base level r weight (enrichBy Bud.solve (A,u)) (4 * (S.card : ℝ) - 6 + b) := by
  let B := Bud.solve (question (A,u))
  have hb := leaf_answer z hA hs ht h
  refine ⟨fun i => 3 * (charge z B (state i) + (pay (r i) u).length),
    fun i => eligible z (hz i) hf hs ht hne hb (state i) (hp i),?_⟩
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (price z hb hw state hm) he

end Poly.Unlock.Register
