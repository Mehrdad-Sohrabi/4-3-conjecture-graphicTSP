import Gap.Slots
import Gap.Pair
import Gap.Connectivity

/-!
# Section 4 and the hypothesis of Theorem 13.1

Use a simple graph F of half-edges and a simple graph U of unit edges.
A component of U that is a cycle has no ring corner by the slot bound.
It is paid if it meets the set P. Counting all payment vertices is a
conservative upper bound for the number of paid cycles. All other
components of U, including isolates, are retained along with F.

A 2-regular component is odd iff its unoriented incidence matrix has
trivial real kernel. We use that algebraic property directly.
-/
noncomputable section
namespace Gap
open Finset Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def capacity (F : SimpleGraph V) (v : V) : ℕ :=
  if (neigh F v).Nonempty then 1 else 2

def Rigid (F : SimpleGraph V) : Prop :=
  ∀ d : V → V → ℝ, (∀ i j, d i j = d j i) →
    (∀ i j, ¬ F.Adj i j → d i j = 0) → (∀ i, deg d i = 0) → d = 0

def ClosedUnits (U : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, (neigh U v).card = 2 ∧ neigh U v ⊆ S

structure Rings (G F : SimpleGraph V) : Prop where
  host : F ≤ G
  degrees : ∀ v, (neigh F v).card = 0 ∨ (neigh F v).card = 2
  rigid : Rigid F

/-- The input just before choosing marks. The penalty already accounts for
each high vertex of current unit degree two and the exceptional 4-cycles. -/
structure Prepared (G : SimpleGraph V) (x : V → V → ℝ) where
  F : SimpleGraph V
  U : SimpleGraph V
  P : Finset V
  rings : Rings G F
  host : U ≤ G
  separate : ∀ i j, U.Adj i j → ¬ F.Adj i j
  safe : SafeTwo U F (capacity F)
  corner : ∀ i j, F.Adj i j → (neigh U i).card ≤ 1
  triangle : ∀ i j k, U.Adj i j → U.Adj j k → U.Adj k i →
    deg x i < 3 → deg x j < 3 → deg x k < 3 → False
  paid : ∀ v, (neigh U v).card = 2 → 3 ≤ deg x v → v ∈ P

def Prepared.budget {x : V → V → ℝ} (A : Prepared G x) : ℝ :=
  A.P.card + ∑ v, |((neigh A.U v).card : ℝ) - capacity A.F v|

/-- An implicit partition, so no arbitrary indexing of the cycles is needed.
Each four-vertex exceptional component is replaced wholesale by its paid
4-cycle. Off these components the actual unit neighbors are kept m. -/
structure Cover (G : SimpleGraph V) where
  F : SimpleGraph V
  U : SimpleGraph V
  P : Finset V
  m : V → Finset V
  rings : Rings G F
  host : U ≤ G
  separate : ∀ i j, U.Adj i j → ¬ F.Adj i j
  corner : ∀ i j, F.Adj i j → (neigh U i).card ≤ 1
  full : Full U (capacity F) m
  noReturn : ∀ v ∉ removed U F, ∀ a ∈ kept m v, ∀ b ∈ kept m v, ¬ F.Adj a b
  ordinary : ∀ S, Closed m S → Disjoint S P →
    (∀ i ∈ S, ∀ j ∈ S, PairSafe G i j) ∧
    (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, j ∈ kept m i → k ∈ kept m j → i ∉ kept m k)

def Cover.defect (C : Cover G) : ℕ :=
  C.P.card + ((centers C.U C.F).card +
    ∑ i ∈ (removed C.U C.F)ᶜ, (capacity C.F i - (kept C.m i).card))

theorem Prepared.cover {x : V → V → ℝ} (A : Prepared G x) (hx : Feasible G x) :
    ∃ C : Cover G, (C.defect : ℝ) ≤ A.budget := by
  have hdeg : DegreeTwo A.F := fun v => by rcases A.rings.degrees v with h | h <;> omega
  have hc (v : V) : capacity A.F v ≤ 2 := by unfold capacity; split <;> decide
  have hr (v w : V) (h : A.F.Adj v w) :
      capacity A.F v = 1 ∧ (neigh A.U v).card ≤ 1 := by
    have hne : (neigh A.F v).Nonempty := ⟨w,mem_neigh.mpr h⟩
    exact ⟨by simp [capacity,hne],A.corner _ _ h⟩
  obtain ⟨m,hm,hn,hs,hb⟩ := marking hdeg hc hr A.safe
  refine ⟨⟨A.F,A.U,A.P,m,A.rings,A.host,A.separate,A.corner,hm,hn,?_⟩,?_⟩
  · intro S hS hP
    have hlo (i : V) (hi : i ∈ S) : deg x i < 3 :=
      lt_of_not_ge fun hh => disjoint_left.mp hP hi (A.paid i (hs S hS i hi) hh)
    have used {i j : V} (h : j ∈ kept m i) : A.U.Adj i j :=
      mem_neigh.mp (hm.subset _ (mem_kept.mp h).1)
    exact ⟨fun i hi j hj => hx.pair_safe (hlo i hi) (hlo j hj),
      fun i hi j hj k hk h1 h2 h3 => A.triangle i j k (used h1) (used h2) (used h3)
        (hlo i hi) (hlo j hj) (hlo k hk)⟩
  · rw [Cover.defect,Nat.cast_add]
    exact add_le_add le_rfl hb

end Gap
