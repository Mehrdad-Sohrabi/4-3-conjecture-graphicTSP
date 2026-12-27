import Poly.LPEllipsoid

/-! Executable block LP calculation with a supplied vertex ordering.

The matrix, its numbering, calls, and conversion of the rational answer
are explicit. The downstream cover statement uses the trimming theorem
of the mathematical development. It does not compute a cover.
-/
namespace Poly.Face
open Finset Gap
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (a : Index V)

def firstLP (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) : V → V → ℚ :=
  readFlow (solveIndexed a.rules.atIndex a.cells.atIndex (flowMatrix G s) flowObjective)

def nextLP (c : Mask V) : Test V :=
  fun rows => decideIndexed (a.labels rows).atIndex a.cols.atIndex
    (matrix (Fintype.card V) c rows)

def compute (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (D : List (V × V)) :
    (V → V → ℚ) × (V → V → ℚ) :=
  let x := firstLP a G s
  (x,select (Fintype.card V) D (nextLP a (classify x)))

theorem firstLP_correct (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card V) (s : V) :
    let x := realify (firstLP a G s)
    Feasible G x ∧ Capped x ∧ cost x = LP G := by
  obtain ⟨w,hw,he⟩ := optimizer_exists hg hn s
  let u := rvec (solveIndexed a.rules.atIndex a.cells.atIndex (flowMatrix G s) flowObjective)
  have hu : Minimizes (flowMatrix G s) flowObjective u :=
    solveIndexed_spec _ _ _ _ ⟨w,hw⟩
  obtain ⟨hx,hc⟩ := (initial_projection G s).mp ⟨u,hu.1,rfl⟩
  have hle : fdot u flowObjective ≤ fdot w flowObjective := hu.2 w hw.1
  rw [flow_value,flow_value,he] at hle
  change Feasible G (X u) ∧ Capped (X u) ∧ cost (X u) = LP G
  exact ⟨hx,hc,by linarith [hx.LP_le]⟩

theorem nextLP_correct (hn : 2 ≤ Fintype.card V) {c : Mask V} {x : Mat V}
    (h : Describes c x) : Answers x (nextLP a c) :=
  fun rows => (decideIndexed_spec (a.labels rows).atIndex a.cols.atIndex _).trans (projection hn h)

theorem compute_correct (hg : TwoConnected G)
    (hn : 4 ≤ Fintype.card V) (s : V) {D : List (V × V)} (hd : Enumerates G D) :
    let x := realify (compute a G s D).1
    let z := realify (compute a G s D).2
    Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
      penalty z ≤ 2 * (LP G - Fintype.card V) := by
  obtain ⟨hx,hc,he⟩ := firstLP_correct a hg (by omega) s
  have hd' : Covers D (realify (firstLP a G s)) :=
    fun i j hn => hd i j (by_contra fun h => hn (hx.supp i j h))
  obtain ⟨hz,hb⟩ := selected_half hn hx hc hd'
    (nextLP_correct a (by omega) (describes_classify _))
  rw [he] at hb
  exact ⟨hx,hc,he,hz,hb⟩

variable {m : ℕ}

theorem compute_cover (hg : TwoConnected G)
    (hn : 4 ≤ Fintype.card V) (s : V) (L : Edges G (Fin m)) :
    let z := realify (compute a G s (order L)).2
    ∃ C : Cover G, (C.defect : ℝ) ≤ penalty z ∧
      penalty z ≤ 2 * (LP G - Fintype.card V) := by
  obtain ⟨hx,_,_,hz,hb⟩ := compute_correct a hg hn s (order_covers L)
  obtain ⟨A,hA⟩ := prepared_from_selection hx hz
  obtain ⟨C,hC⟩ := A.cover hx
  exact ⟨C,hC.trans_eq hA,hb⟩

theorem compute_cost (s : V) (L : Edges G (Fin m)) :
    1 + (plan (Fintype.card V) (order L)).calls
      (nextLP a (classify (firstLP a G s))) ≤ 14*m + 4*Fintype.card V + 3 := by
  have hh := select_cost (nextLP a (classify (firstLP a G s))) (Fintype.card V) (order L)
  rw [order_length] at hh
  exact (Nat.add_le_add_left hh 1).trans (by omega)

end Poly.Face
