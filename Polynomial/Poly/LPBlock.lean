import Poly.LPFlowSize
import Poly.LPSize
import Gap.Connectivity

/-!
From a standard integer-matrix LP oracle to the exact two vectors on a
2-connected block. The first call uses a linear objective. The later
calls have zero objective and inspect only the feasibility bit.
-/
namespace Poly.Face
open Finset Gap
variable {I J V : Type}

abbrev MatrixLP (I J : Type) := I → (J → ℤ) × ℤ
structure Optimize where
  test : {I J : Type} → [Fintype I] → [Fintype J] → MatrixLP I J → Bool
  solve : {I J : Type} → [Fintype I] → [Fintype J] → MatrixLP I J → (J → ℤ) → J → ℚ
def rvec (a : J → ℚ) : J → ℝ := fun j => (a j : ℝ)
def linear [Fintype J] (c : J → ℤ) (u : J → ℝ) : ℝ := ∑ j, c j * u j
def satisfies [Fintype J] (A : MatrixLP I J) (u : J → ℝ) :=
  ∀ i, linear (A i).1 u ≤ ((A i).2 : ℝ)
def Minimizes [Fintype J] (A : MatrixLP I J) (c : J → ℤ) (u : J → ℝ) :=
  satisfies A u ∧ ∀ w, satisfies A w → linear c u ≤ linear c w

structure Correct (opt : Optimize) : Prop where
  feasible : ∀ {I J : Type} [Fintype I] [Fintype J] (A : MatrixLP I J),
    opt.test A = true ↔ ∃ u, satisfies A u
  minimize : ∀ {I J : Type} [Fintype I] [Fintype J] (A : MatrixLP I J) (c : J → ℤ),
    (∃ u, Minimizes A c u) → Minimizes A c (rvec (opt.solve A c))

variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x : Mat V}

theorem feasible_block (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) :
    ∃ x, Feasible G x := by
  let w := fun i j => if G.Adj i j then (2 : ℝ) else 0
  have non (i j) : 0 ≤ w i j := by unfold w; split <;> norm_num
  refine ⟨w,fun i j => if_congr (G.adj_comm i j) rfl rfl,non,fun i j h => ite_eq_right h,?_⟩
  intro S hs hs'
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_of_forall hs')
  obtain ⟨k,hki,hkj⟩ := third_vertex hn (show i ≠ j by rintro rfl; contradiction)
  have cross : ∃ a ∈ S, ∃ b ∈ Sᶜ, G.Adj a b := by
    by_cases hk : k ∉ S
    · obtain ⟨a,ha,b,hb,_,he⟩ := hg k S hk ⟨i,hi⟩ ⟨j,hj,hkj.symm⟩
      exact ⟨a,ha,b,mem_compl.mpr hb,he⟩
    obtain ⟨a,ha,b,hb,_,he⟩ := hg k Sᶜ (by simpa using hk) ⟨j,mem_compl.mpr hj⟩
      ⟨i,by simpa,hki.symm⟩
    exact ⟨b,by simpa using hb,a,ha,he.symm⟩
  obtain ⟨a,ha,b,hb,he⟩ := cross
  exact le_trans (show 2 ≤ w a b by simp [w,he])
    ((single_le_sum (fun j _ => non a j) hb).trans
      (single_le_sum (f := fun i => ∑ j ∈ Sᶜ, w i j)
        (fun i _ => sum_nonneg fun j _ => non i j) ha))

theorem initial_projection (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) :
    (∃ u, Matches u (flowMatrix G s) ∧ X u = x) ↔ Feasible G x ∧ Capped x := by
  rw [← flow_projection s]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨W u,(flowMatrix_iff u G s).mp hu⟩
  rintro ⟨w,hw⟩
  let u : Cell V → ℝ := Sum.elim (fun p => x p.1 p.2) (fun p => w p.1 p.2.1 p.2.2)
  exact ⟨u,(flowMatrix_iff u G s).mpr hw,rfl⟩

theorem optimizer_exists (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (s : V) :
    ∃ u, Minimizes (flowMatrix G s) flowObjective u ∧ cost (X u) = LP G := by
  obtain ⟨x,hx,he⟩ := LP_attained (feasible_block hg hn)
  obtain ⟨z,hz,hc,hle⟩ := cap_feasible (hg.bridgeless hn) hx
  obtain ⟨u,hu,rfl⟩ := (initial_projection G s).mpr ⟨hz,hc⟩
  have heq := le_antisymm (hle.trans_eq he) hz.LP_le
  refine ⟨u,⟨hu,?_⟩,heq⟩
  intro w hw
  have hw' := ((initial_projection G s).mp ⟨w,hw,rfl⟩).1
  change fdot u flowObjective ≤ fdot w flowObjective
  rw [flow_value,flow_value,heq]
  exact mul_le_mul_of_nonneg_left hw'.LP_le (by norm_num)

def start (opt : Optimize) (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) : V → V → ℚ :=
  readFlow (opt.solve (flowMatrix G s) flowObjective)

def checkLP (opt : Optimize) : Oracle V :=
  fun {_} [_] A => opt.test A

def block (opt : Optimize) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (D : List (V × V)) : (V → V → ℚ) × (V → V → ℚ) :=
  let a := start opt G s
  (a,select (Fintype.card V) D (useLP (checkLP opt) (classify a)))

variable {opt : Optimize}

theorem start_correct (hs : Correct opt) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card V) (s : V) :
    let x := realify (start opt G s)
    Feasible G x ∧ Capped x ∧ cost x = LP G := by
  obtain ⟨w,hw,he⟩ := optimizer_exists hg hn s
  let u := rvec (opt.solve (flowMatrix G s) flowObjective)
  have hu : Minimizes (flowMatrix G s) flowObjective u := hs.minimize _ _ ⟨w,hw⟩
  obtain ⟨hx,hc⟩ := (initial_projection G s).mp ⟨u,hu.1,rfl⟩
  have hle : fdot u flowObjective ≤ fdot w flowObjective := hu.2 w hw.1
  rw [flow_value,flow_value,he] at hle
  change Feasible G (X u) ∧ Capped (X u) ∧ cost (X u) = LP G
  exact ⟨hx,hc,by linarith [hx.LP_le]⟩

def Enumerates (G : SimpleGraph V) (D : List (V × V)) : Prop :=
  ∀ i j, G.Adj i j → (i,j) ∈ D

theorem block_correct (hs : Correct opt) (hg : TwoConnected G)
    (hn : 4 ≤ Fintype.card V) (s : V) {D : List (V × V)} (hd : Enumerates G D) :
    let x := realify (block opt G s D).1
    let z := realify (block opt G s D).2
    Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
      penalty z ≤ 2 * (LP G - Fintype.card V) := by
  obtain ⟨hx,hc,he⟩ := start_correct hs hg (by omega) s
  have hd' : Covers D (realify (start opt G s)) :=
    fun i j hn => hd i j (by_contra fun h => hn (hx.supp i j h))
  have hs' : Exact (checkLP opt : Oracle V) := fun A => hs.feasible A
  obtain ⟨hz,hb⟩ := select_correct hs' hn hx hc hd' (describes_classify _)
  rw [he] at hb
  exact ⟨hx,hc,he,hz,hb⟩

end Poly.Face
