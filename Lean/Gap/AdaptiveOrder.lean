import Gap.AdaptiveMatching
import Gap.TerminalThree

/-! # Changing the source and sink orientations

Only reservations vary. A missing reserved label costs two extra copies.
The reservation counts below are taken over entire subdivided edges,
so reversing a chain does not affect its interior charge.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Labelled
open scoped Classical
noncomputable section

variable {V E X Y : Type} [Fintype E] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {s r t : V} {J : MGraph}

/-- Physical labels point down a rank, with one or two exits per
nonsink vertex. A pair must be saturated in the completion. -/
structure Order (G : SimpleGraph V) (t : V) (E : Type) [Fintype E] where
  a : E → V
  b : E → V
  rank : V → ℕ
  physical : ∀ e, G.Adj (a e) (b e)
  down : ∀ e, rank (b e) < rank (a e)
  last : exits a t = ∅
  sizes : ∀ v, v ≠ t → (exits a v).card = 1 ∨ (exits a v).card = 2

namespace Order

variable (O : Order G t E)

/-- A sole outgoing label is reserved. -/
def reserve (e : E) : Bool := decide ((exits O.a (O.a e)).card = 1)

/-- Reservation counts pushed down to the kernel. -/
def count (φ : E → J.Edge) (j : J.Edge) : ℝ :=
  ∑ e ∈ univ.filter (fun e => φ e = j), if O.reserve e then 1 else 0

/-- The realized size counts physical labels with multiplicity. -/
def size (φ : E → J.Edge) (B : J.Edge → Bool) : ℝ :=
  ∑ e, (copies O.reserve (fun e => B (φ e)) e : ℝ)

theorem price_eq : (∑ e, price O.reserve e) = 4 * ((Fintype.card V : ℝ) - 1) := by
  calc
    _ = ∑ v, ∑ e ∈ exits O.a v, price O.reserve e := (sum_fiberwise univ O.a _).symm
    _ = ∑ v : V, (4 - if v = t then 4 else (0 : ℝ)) := by
      apply sum_congr rfl
      intro v _
      by_cases hv : v = t
      · simp [hv,O.last]
      have hp : ∀ e ∈ exits O.a v, price O.reserve e =
          if (exits O.a v).card = 1 then (4 : ℝ) else 2 := by
        intro e he
        simp [reserve,price,(mem_filter.mp he).2]
      rw [sum_congr rfl hp]
      rcases O.sizes v hv with h|h <;> norm_num [hv,h]
    _ = _ := by simp [sum_sub_distrib]; ring

theorem mean {I : Type} [Fintype I] (p : I → ℝ) (B : I → J.Edge → Bool)
    (hs : (∑ i, p i) = 1) (hm : ∀ j, (∑ i, if B i j then p i else 0) = 2/3) (φ : E → J.Edge) :
    ∑ i, p i * (3 * O.size φ (B i)) = 4 * ((Fintype.card V : ℝ) - 1) := by
  simp only [size,mul_sum]
  rw [sum_comm,← O.price_eq]
  exact sum_congr rfl fun e _ => mean_price p (fun i e => B i (φ e)) hs
    (fun e => hm _) O.reserve e

omit [Fintype V] in
theorem size_eq (φ : E → J.Edge) (B : J.Edge → Bool) :
    O.size φ B = (∑ e, if B (φ e) then (1 : ℝ) else 0) +
      2 * ∑ j, (if B j then 0 else O.count φ j) := by
  have hsum : (∑ j, if B j then 0 else O.count φ j) =
      ∑ e, if B (φ e) then (0 : ℝ) else if O.reserve e then 1 else 0 := by
    rw [← sum_fiberwise univ φ (fun e =>
      if B (φ e) then (0 : ℝ) else if O.reserve e then 1 else 0)]
    apply sum_congr rfl
    intro j _
    unfold count
    by_cases h : B j
    · rw [ite_eq_left h]
      exact (sum_eq_zero fun e he => by simp [(mem_filter.mp he).2,h]).symm
    · rw [ite_eq_right h]
      exact sum_congr rfl fun e he => by simp [(mem_filter.mp he).2,h]
  rw [hsum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  cases he : B (φ e) <;> cases hr : O.reserve e <;> norm_num [copies,he,hr]

end Order

/-- The two cycle edges and spare at one cubic vertex. -/
structure Turn (J : MGraph) where
  v : ℕ
  mem : v ∈ J.verts
  left : J.Edge
  right : J.Edge
  spare : J.Edge
  lr : left ≠ right
  ls : left ≠ spare
  rs : right ≠ spare
  incident : ∀ e, J.Incident e v ↔ e = left ∨ e = right ∨ e = spare

def mark (e j : J.Edge) : ℝ := if j = e then 1 else 0

theorem Turn.matching (D : Turn J) (B : J.Edge → Bool)
    (hB : IsPerfectMatching J (fun j => B j = false)) :
    (if B D.left then (0 : ℝ) else 1) + (if B D.right then 0 else 1) +
      (if B D.spare then 0 else 1) = 1 := by
  have h := hB D.v D.mem
  unfold degIn at h
  have h' : (({D.left,D.right,D.spare} : Finset J.Edge).filter
      (fun e => B e = false)).card = 1 := by
    rw [← h]
    congr 1
    ext e
    simp [D.incident]; tauto
  rw [card_filter,sum_insert (by simp [D.lr,D.ls]),sum_insert (by simp [D.rs]),sum_singleton] at h'
  cases hl : B D.left <;> cases hr : B D.right <;> cases hs : B D.spare <;>
    simp [hl,hr,hs] at h' ⊢

/-- Local reservation rule for two adjustable cycles. The source
meeting point x reserves its spare, and the sink branching point y
frees both incident cycle labels. The common part includes fixed
reservations and the contribution of degree-two interiors. -/
structure Variations (G : SimpleGraph V) (t : V) (J : MGraph)
    (φ : E → J.Edge) (X Y : Type) where
  C : X → Turn J
  D : Y → Turn J
  orient : X → Y → Order G t E
  common : J.Edge → ℝ
  rule : ∀ x y j, (orient x y).count φ j + mark (D y).left j + mark (D y).right j =
    common j + mark (C x).spare j

variable {φ : E → J.Edge} (A : Variations G t J φ X Y)

def fee (B : J.Edge → Bool) (e : J.Edge) : ℝ := if B e then 0 else 1

def Variations.base (B : J.Edge → Bool) : ℝ :=
  (∑ e, if B (φ e) then (1 : ℝ) else 0) + 2 * (∑ j, fee B j * A.common j) - 2

omit [Fintype V] in
/-- For a fixed two-factor the entire variable charge is the cost of
doubling the two missing spares at the chosen vertices. -/
theorem Variations.size_eq (B : J.Edge → Bool)
    (hB : IsPerfectMatching J (fun j => B j = false)) (x : X) (y : Y) :
    (A.orient x y).size φ B = A.base B +
      2 * fee B (A.C x).spare + 2 * fee B (A.D y).spare := by
  have hm (e) : ∑ j, fee B j * mark e j = fee B e := by simp [mark,mul_ite]
  have he := sum_congr (s₁ := univ) rfl (fun j _ => congrArg (fun r : ℝ => fee B j * r)
    (A.rule x y j))
  simp only [mul_add,sum_add_distrib,hm] at he
  have ht : fee B (A.D y).left + fee B (A.D y).right + fee B (A.D y).spare = 1 :=
    (A.D y).matching B hB
  have hr (j : J.Edge) : (if B j then 0 else (A.orient x y).count φ j) =
      fee B j * (A.orient x y).count φ j := by simp [fee,ite_mul]
  rw [Order.size_eq]
  simp only [hr,base]
  linarith

end
end Gap.Adaptive
