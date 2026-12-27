import Poly.LPTransfer

/-! Sizes of the actual signed-binary inputs to the ellipsoid routines. -/
namespace Poly.Face
open Cslib.Complexity Turing.MultiTapeTM
variable {I J V : Type} {m n B : ℕ}

abbrev feasibilityInput := encPair encUnary LPFeasibility.encSystem
abbrev optimizationInput := encPair feasibilityInput (encList encIntBin)

theorem int_size {z : ℤ} (h : |z| ≤ (B : ℤ)) : (encIntBin z).length ≤ B+1 := by
  rw [length_encIntBin]
  have hz : z.natAbs ≤ B := by exact_mod_cast (show (z.natAbs : ℤ) ≤ B by
    rw [Int.natCast_natAbs]; exact h)
  exact Nat.add_le_add_right ((Nat.size_le_self _).trans hz) _

theorem coeff_size {xs : List ℤ} (h : ∀ z ∈ xs, |z| ≤ 3) :
    (encList encIntBin xs).length ≤ xs.length * 9 :=
  length_encList_le encIntBin xs (b := 3+1) (fun z hz => int_size (h z hz))

def wireSize (n m B : ℕ) := 2*n + 1 + m * (2 * (2 * (n * 9) + 1 + (B+1)) + 1)

theorem render_feasibility (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J)
    (h : ∀ i, (∀ j, |(A i).1 j| ≤ 3) ∧ |(A i).2| ≤ (B : ℤ)) :
    (feasibilityInput (n,render r e A)).length ≤ wireSize n m B := by
  have hsize := render_size (M := 3) (B := (B : ℤ)) r e A h
  have hrow (row : LinearInequality) (hr : row ∈ render r e A) :
      (encLinearInequality row).length ≤ 2 * (n * 9) + 1 + (B+1) := by
    obtain ⟨hc,hb⟩ := hsize row hr
    have hl := coeff_size hc
    rw [(render_shape r e A).2 _ hr] at hl
    change (encPair (encList encIntBin) encIntBin (row.coeffs,row.bound)).length ≤ _
    rw [length_encPair]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _) (int_size hb)
  have hlen := length_encList_le encLinearInequality _ hrow
  rw [(render_shape r e A).1] at hlen
  rw [feasibilityInput,length_encPair,wireSize]
  simp only [encUnary_apply,List.length_replicate]
  exact Nat.add_le_add_left hlen _

theorem render_objective (r : Fin m ≃ I) (e : Fin n ≃ J) (A : MatrixLP I J)
    (h : ∀ i, (∀ j, |(A i).1 j| ≤ 3) ∧ |(A i).2| ≤ (B : ℤ))
    (c : J → ℤ) (hc : ∀ j, |c j| ≤ 3) :
    (optimizationInput ((n,render r e A),coeffs e c)).length ≤ 2 * wireSize n m B + 1 + n * 9 := by
  have ho : (encList encIntBin (coeffs e c)).length ≤ n * 9 := by
    refine (coeff_size ?_).trans (by simp)
    intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact hc _
  rw [optimizationInput,length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (render_feasibility r e A h)) _) ho

def initialBits (n : ℕ) :=
  2 * wireSize (n^3 + n^2) (3*n^3 + 5*n^2) 2 + 1 + (n^3 + n^2)*9

def tieBits (n d : ℕ) :=
  wireSize (n^2+n) (n^3 + 4*n^2 + 5*n + (2*d+2)) (d + 3*n + 5)

variable [Fintype V] [DecidableEq V] (a : Index V)

def objectiveData (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) :=
  ((a.cells.size,render a.rules.atIndex a.cells.atIndex (flowMatrix G s)),
    coeffs a.cells.atIndex flowObjective)

theorem objective_length (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) :
    (optimizationInput (objectiveData a G s)).length ≤ initialBits (Fintype.card V) := by
  have hr := render_objective (B:=2) a.rules.atIndex a.cells.atIndex (flowMatrix G s)
    (fun i => ⟨fun j => (flow_coefficients G s i).1 j |>.trans (by norm_num),
      (flow_coefficients G s i).2⟩)
    flowObjective (fun j => (flow_objective_small j).trans (by norm_num))
  refine hr.trans ?_
  rw [Index.size_eq,Index.size_eq,flow_dimensions.1,flow_dimensions.2]
  exact le_rfl

def feasibilityData (c : Mask V) (rows : Rows V) :=
  (a.cols.size,render (a.labels rows).atIndex a.cols.atIndex (matrix (Fintype.card V) c rows))

theorem feasibility_length (c : Mask V) {d : ℕ} {rows : Rows V}
    (hr : Small (2*d+2) (d + 2*Fintype.card V + 2) rows) :
    (feasibilityInput (feasibilityData a c rows)).length ≤ tieBits (Fintype.card V) d := by
  have hp (i) : Tiny (d + 3*Fintype.card V + 5) (matrix (Fintype.card V) c rows i) := by
    obtain ⟨ha,hb⟩ := small_coefficients c (Fintype.card V) hr i
    exact ⟨ha,hb.trans (Int.ofNat_le.mpr (by omega))⟩
  have hs := render_feasibility (B:=d + 3*Fintype.card V + 5)
    (a.labels rows).atIndex a.cols.atIndex (matrix (Fintype.card V) c rows) hp
  refine hs.trans ?_
  rw [Index.size_eq,Index.size_eq,(dimensions rows).1,(dimensions rows).2]
  unfold wireSize tieBits
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left hr.1 _)) _

def Program.All (P : Rows V → Prop) : Program V → Prop
  | .done _ => True
  | .ask rows k => P rows ∧ ∀ b, (k b).All P

omit [Fintype V] [DecidableEq V] in
theorem Program.Safe.all {count size : ℕ} {p : Program V} (h : p.Safe count size)
    {P : Rows V → Prop} (hp : ∀ rows, Small count size rows → P rows) :
    p.All P := by
  induction p with
  | done => trivial
  | ask rows k ih =>
    rw [Program.Safe] at h
    exact ⟨hp _ h.1, fun b => ih b (h.2 b)⟩

theorem plan_length (c : Mask V) (D : List (V × V)) :
    (plan (Fintype.card V) D).All (fun rows =>
      (feasibilityInput (feasibilityData a c rows)).length ≤ tieBits (Fintype.card V) D.length) :=
  (select_size _ _).all (fun _ hr => feasibility_length a c hr)

end Poly.Face
