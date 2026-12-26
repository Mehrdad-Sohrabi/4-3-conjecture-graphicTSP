import Gap.AdaptiveEven

/-! # Expanding two path levels of an acyclic orientation

Keep a single height for each contracted cycle. On expansion, equal-height
labels occur on the path at the source and the path at the sink. Orient
them towards a chosen meeting point on the former and away from a chosen
branch point on the latter. Labels between heights keep their orientation.
-/

namespace Gap.Adaptive
open Finset Labelled GraphicTSP
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {s t : V}

/-- Levels of the physical graph, before the two paths are oriented.
The incident sets count actual labels, including parallel edges. -/
structure Levels (G : SimpleGraph V) (t : V) (E : Type) where
  a : E → V
  b : E → V
  adj : ∀ e, G.Adj (a e) (b e)
  height : V → ℕ
  top : ℕ
  bottom : ℕ
  ne : top ≠ bottom
  t_top : height t ≠ top
  t_bottom : height t ≠ bottom
  parallel : ∀ e, height (a e) = height (b e) →
    height (a e) = top ∨ height (a e) = bottom

namespace Levels

variable (L : Levels G t E)

abbrev At (k : ℕ) := {v // L.height v = k}

def other (v : V) (e : E) := if L.a e = v then L.b e else L.a e

def lower (v : V) := (inc L.a L.b v).filter fun e => L.height (L.other v e) < L.height v

def possible (v : V) := (inc L.a L.b v).filter fun e => L.height (L.other v e) ≤ L.height v

def across (v : V) := (inc L.a L.b v).filter fun e => L.height (L.other v e) = L.height v

def toward (d : V → ℕ) (v : V) := (L.across v).filter fun e => d (L.other v e) < d v

/-- A distance from a specified point has no ties on path labels,
and a unique descending direction at every other point. -/
structure Metric (k : ℕ) (x : L.At k) where
  dist : V → ℕ
  sep : ∀ v, L.height v = k → ∀ e ∈ L.across v, dist (L.other v e) ≠ dist v
  near : ∀ v, L.height v = k → (L.toward dist v).card = if v = x.val then 0 else 1

/-- At the source there is one lower spare per path vertex. At the
sink the two path or terminal edges are the only possible exits.
The rest of the orientation is fixed. -/
structure Layout where
  source : ∀ x : L.At L.top, L.Metric L.top x
  sink : ∀ y : L.At L.bottom, L.Metric L.bottom y
  first : ∀ v, L.height v = L.top → (L.lower v).card = 1
  finalPair : ∀ v, L.height v = L.bottom → (L.possible v).card = 2
  last : L.lower t = ∅
  rest : ∀ v, v ≠ t → L.height v ≠ L.top → L.height v ≠ L.bottom →
    (L.lower v).card = 1 ∨ (L.lower v).card = 2

variable {L}
namespace Layout
variable (F : Layout L) (x : L.At L.top) (y : L.At L.bottom)

/-- Spacing between consecutive heights, large enough for either path. -/
def gap : ℕ := 1 + ∑ v, ((F.source x).dist v + (F.sink y).dist v)

def offset (v : V) : ℕ :=
  if L.height v = L.top then (F.source x).dist v
  else if L.height v = L.bottom then F.gap x y - 1 - (F.sink y).dist v
  else 0

def rank (v : V) : ℕ := F.gap x y * L.height v + F.offset x y v

theorem bound (v : V) :
    (F.source x).dist v + (F.sink y).dist v < F.gap x y := by
  have h := single_le_sum (s := univ) (f := fun u => (F.source x).dist u + (F.sink y).dist u)
    (fun _ _ => Nat.zero_le _) (mem_univ v)
  unfold gap
  omega

theorem lower_rank {v w : V} (hv : L.height w < L.height v) :
    F.rank x y w < F.rank x y v := by
  have h := Nat.mul_le_mul_left (F.gap x y) (show L.height w + 1 ≤ L.height v by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  have hw : F.offset x y w < F.gap x y := by
    have := F.bound x y w
    unfold offset
    split_ifs <;> omega
  unfold rank
  omega

theorem top_rank {v w : V} (hv : L.height v = L.top) (hw : L.height w = L.top) :
    F.rank x y w < F.rank x y v ↔ (F.source x).dist w < (F.source x).dist v := by
  simp [rank,offset,hv,hw]

theorem bottom_rank {v w : V} (hv : L.height v = L.bottom) (hw : L.height w = L.bottom) :
    F.rank x y w < F.rank x y v ↔ (F.sink y).dist v < (F.sink y).dist w := by
  have hv' := F.bound x y v
  have hw' := F.bound x y w
  simp only [rank,offset,hv,hw,ite_eq_right L.ne.symm,ite_true]
  omega

theorem distinct (e : E) : F.rank x y (L.a e) ≠ F.rank x y (L.b e) := by
  rcases lt_trichotomy (L.height (L.a e)) (L.height (L.b e)) with hl|hl|hl
  · exact (F.lower_rank x y hl).ne
  · have ha : e ∈ L.across (L.a e) := by simp [across,other,inc,hl]
    have ho : L.other (L.a e) e = L.b e := by simp [other]
    rcases L.parallel e hl with h|h
    · have he := (F.source x).sep _ h _ ha
      rw [ho] at he
      rcases lt_or_gt_of_ne he with he|he
      · exact ((F.top_rank x y h (hl.symm.trans h)).mpr he).ne.symm
      · exact ((F.top_rank x y (hl.symm.trans h) h).mpr he).ne
    · have he := (F.sink y).sep _ h _ ha
      rw [ho] at he
      rcases lt_or_gt_of_ne he with he|he
      · exact ((F.bottom_rank x y (hl.symm.trans h) h).mpr he).ne
      · exact ((F.bottom_rank x y h (hl.symm.trans h)).mpr he).ne.symm
  · exact (F.lower_rank x y hl).ne.symm

def tail (e : E) : V := if F.rank x y (L.b e) < F.rank x y (L.a e) then L.a e else L.b e
def head (e : E) : V := if F.rank x y (L.b e) < F.rank x y (L.a e) then L.b e else L.a e

theorem edge (e : E) :
    (F.tail x y e = L.a e ∧ F.head x y e = L.b e) ∨
    (F.tail x y e = L.b e ∧ F.head x y e = L.a e) := by
  unfold tail head
  split <;> simp

theorem down (e : E) : F.rank x y (F.head x y e) < F.rank x y (F.tail x y e) := by
  have := F.distinct x y e
  unfold tail head
  split <;> omega

theorem mem (e : E) (v : V) : e ∈ exits (F.tail x y) v ↔
    e ∈ inc L.a L.b v ∧ F.rank x y (L.other v e) < F.rank x y v := by
  have h := F.edge x y e
  have hn := (L.adj e).ne
  have hd := F.down x y e
  simp only [exits,inc,mem_filter,mem_univ,true_and,other]
  split <;> grind

theorem possible_exit (v : V) : exits (F.tail x y) v ⊆ L.possible v := by
  intro e he
  obtain ⟨hi,hl⟩ := (F.mem x y _ _).mp he
  exact mem_filter.mpr ⟨hi,le_of_not_gt (fun h => hl.asymm (F.lower_rank x y h))⟩

theorem fixed_exit (v : V) : L.lower v ⊆ exits (F.tail x y) v := by
  intro e he
  obtain ⟨hi,hl⟩ := mem_filter.mp he
  exact (F.mem x y _ _).mpr ⟨hi,F.lower_rank x y hl⟩

theorem fixed {v : V} (ht : L.height v ≠ L.top) (hb : L.height v ≠ L.bottom) :
    exits (F.tail x y) v = L.lower v := by
  refine Subset.antisymm ?_ (F.fixed_exit x y v)
  intro e he
  obtain ⟨hi,hl⟩ := mem_filter.mp (F.possible_exit x y v he)
  refine mem_filter.mpr ⟨hi,lt_of_le_of_ne hl ?_⟩
  intro heq
  have hn := L.parallel e
  simp only [inc,mem_filter,mem_univ,true_and] at hi
  unfold other at heq
  split at heq <;> grind

end Layout
end Levels
end
end Gap.Adaptive
