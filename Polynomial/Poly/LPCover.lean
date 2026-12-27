import Poly.LPBlock
import Poly.Incidence
import Gap.Construction

/-! LP output and cover accounting for an edge-labelled block.

The LP calculation produces rational matrices. The final combinatorial
implication here uses the existence proof of cover trimming from Gap.
-/
namespace Poly.Face
open Finset Gap Slots
variable {V : Type} {m : ℕ} {G : SimpleGraph V}

/-- Scan both directed entries of every labelled undirected edge. -/
def order (L : Edges G (Fin m)) : List (V × V) :=
  List.ofFn (fun i => (L.a i,L.b i)) ++ List.ofFn (fun i => (L.b i,L.a i))

theorem order_length (L : Edges G (Fin m)) : (order L).length = 2*m := by
  simp [order,two_mul]

theorem order_covers (L : Edges G (Fin m)) : Enumerates G (order L) := by
  intro i j h
  obtain ⟨e,he⟩ := L.full i j h
  rw [order,List.mem_append]
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl (List.mem_ofFn.mpr ⟨e,Prod.ext h₁ h₂⟩)
  exact .inr (List.mem_ofFn.mpr ⟨e,Prod.ext h₂ h₁⟩)

variable [Fintype V] [DecidableEq V]

theorem prepared_from_selection {x z : Mat V} (hx : Feasible G x) (hz : HalfOptimal x z) :
    ∃ A : Prepared G x, A.budget = penalty z := by
  have hu : Unsplit z := fun i => by rcases hz.frac_degree i with h|h <;> omega
  have ho : NoObstruction x z := fun _ _ _ => no_obstruction hz hu
  obtain ⟨d,hd⟩ := simultaneous (hz.cycles hu) (hz.rings_rigid hu) x
  exact Change.prepare hz hu hd hx ho

variable [DecidableRel G.Adj] {opt : Optimize}

/-- One objective call and a bounded number of feasibility calls. -/
def blockCalls (opt : Optimize) (s : V) (L : Edges G (Fin m)) : ℕ :=
  1 + (plan (Fintype.card V) (order L)).calls (useLP (checkLP opt) (classify (start opt G s)))

theorem block_cost (opt : Optimize) (s : V) (L : Edges G (Fin m)) :
    blockCalls opt s L ≤ 14*m + 4*Fintype.card V + 3 := by
  unfold blockCalls
  have hh := select_cost (useLP (checkLP opt) (classify (start opt G s)))
    (Fintype.card V) (order L)
  rw [order_length] at hh
  exact (Nat.add_le_add_left hh 1).trans (by omega)

theorem block_cover (hs : Correct opt) (hg : TwoConnected G)
    (hn : 4 ≤ Fintype.card V) (s : V) (L : Edges G (Fin m)) :
    let z := realify (block opt G s (order L)).2
    ∃ C : Cover G, (C.defect : ℝ) ≤ penalty z ∧
      penalty z ≤ 2 * (LP G - Fintype.card V) := by
  obtain ⟨hx,_,_,hz,hb⟩ := block_correct hs hg hn s (order_covers L)
  obtain ⟨A,hA⟩ := prepared_from_selection hx hz
  obtain ⟨C,hC⟩ := A.cover hx
  exact ⟨C,hC.trans_eq hA,hb⟩

end Poly.Face
