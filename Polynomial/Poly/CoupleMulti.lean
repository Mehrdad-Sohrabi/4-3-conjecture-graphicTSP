import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Splicing selected labelled multigraphs

The endpoints of each selected edge are stored explicitly. The edge type
distinguishes parallel copies. A loop, if present, contributes two to a
degree. The component count is a proof statistic and is never evaluated
by the coupling procedure.
-/

namespace Poly.Coupling

structure Multi (V E : Type) where
  a : E → V
  b : E → V

namespace Multi
open Finset
variable {V W E F : Type}

/-- The quotient identifies precisely the endpoints connected by chains
of edges. Each component of a spanning 2-regular multigraph is one cycle. -/
def step (G : Multi V E) (i j : V) : Prop := ∃ e, G.a e = i ∧ G.b e = j

noncomputable def count (G : Multi V E) : ℕ := Nat.card (Quot G.step)

/-- Components can be colored independently. This characterization gives
a counting proof without choosing roots or enumerating components. -/
def Coloring (G : Multi V E) := {f : V → Bool // ∀ e, f (G.a e) = f (G.b e)}

def coloringEquiv (G : Multi V E) : G.Coloring ≃ (Quot G.step → Bool) where
  toFun c := Quot.lift c.val (by
    rintro _ _ ⟨e,rfl,rfl⟩
    exact c.property e)
  invFun f := ⟨fun v => f (Quot.mk _ v),
    fun e => congrArg f (Quot.sound (show G.step (G.a e) (G.b e) from ⟨e,rfl,rfl⟩))⟩
  left_inv _ := rfl
  right_inv _ := by funext x; induction x using Quot.ind; rfl

instance (G : Multi V E) [Finite V] : Finite G.Coloring := by
  unfold Coloring
  infer_instance

theorem color_count [Finite V] (G : Multi V E) : Nat.card G.Coloring = 2 ^ G.count := by
  rw [Nat.card_congr G.coloringEquiv,Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_bool]
  rfl

/-- Disjoint union of the selected internal edges in the two children. -/
def union (G : Multi V E) (H : Multi W F) : Multi (V ⊕ W) (E ⊕ F) :=
  ⟨Sum.map G.a H.a, Sum.map G.b H.b⟩

def add (G : Multi V E) (p q : V) : Multi V (Option E) :=
  ⟨fun e => e.elim p G.a, fun e => e.elim q G.b⟩

/-- A selected hub contributes just two spokes. -/
def hub (G : Multi V E) (p q : V) : Multi (Option V) (Option (Option E)) :=
  let base : Multi (Option V) E := ⟨some ∘ G.a,some ∘ G.b⟩
  (base.add (some q) none).add (some p) none

/-- The two crossing labels are paired by the common boundary state. -/
def glue (G : Multi V E) (H : Multi W F) (p q : V) (r s : W) :
    Multi (V ⊕ W) (Option (Option (E ⊕ F))) :=
  ((G.union H).add (.inl q) (.inr s)).add (.inl p) (.inr r)

def colorUnion (G : Multi V E) (H : Multi W F) :
    (G.union H).Coloring ≃ G.Coloring × H.Coloring where
  toFun c := (⟨fun i => c.val (.inl i),fun e => c.property (.inl e)⟩,
              ⟨fun j => c.val (.inr j),fun e => c.property (.inr e)⟩)
  invFun z := ⟨Sum.elim z.1.val z.2.val, by
    rintro (i|j)
    · exact z.1.property i
    exact z.2.property j⟩
  left_inv _ := by apply Subtype.ext; funext x; cases x <;> rfl
  right_inv _ := rfl

theorem count_union [Finite V] [Finite W] (G : Multi V E) (H : Multi W F) :
    (G.union H).count = G.count + H.count := by
  apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
  change 2 ^ (G.union H).count = 2 ^ (G.count + H.count)
  rw [pow_add,← color_count,← color_count,← color_count,Nat.card_congr (colorUnion G H),
    Nat.card_prod]

variable [Fintype E] [DecidableEq V]

def degree (G : Multi V E) (x : V) : ℕ :=
  ∑ e, ((if G.a e = x then 1 else 0) + (if G.b e = x then 1 else 0))

def Factor (G : Multi V E) : Prop := ∀ x, G.degree x = 2

def Open (G : Multi V E) (p q : V) : Prop :=
  ∀ x, G.degree x + (if p = x then 1 else 0) + (if q = x then 1 else 0) = 2

theorem degree_add (G : Multi V E) (p q x : V) :
    (G.add p q).degree x = G.degree x +
      (if p = x then 1 else 0) + (if q = x then 1 else 0) := by
  simp only [degree,Fintype.sum_option,add,Option.elim]
  ac_rfl

theorem add_iff (G : Multi V E) (p q : V) : (G.add p q).Factor ↔ G.Open p q := by
  simp only [Factor,degree_add,Open]

theorem hub_iff (G : Multi V E) (p q : V) : (G.hub p q).Factor ↔ G.Open p q := by
  constructor
  · intro h x
    have hx := h (some x)
    simp only [hub,degree_add] at hx
    simp [degree] at hx
    unfold degree
    omega
  intro h x
  cases x with
  | none => simp only [hub,degree_add]; simp [degree]
  | some x =>
    have hx := h x
    simp only [hub,degree_add]
    simp [degree] at hx ⊢
    omega

/-- The endpoint colors agree by summing the degrees over either color
class. This works for coincident endpoints and for parallel edges. -/
theorem Open.same [Fintype V] {G : Multi V E} {p q : V} (h : G.Open p q) (c : G.Coloring) :
    c.val p = c.val q := by
  let w (i : V) := if c.val i then 1 else 0
  have ht : ∑ i, w i * G.degree i = 2 * ∑ e, w (G.a e) := by
    unfold degree
    simp only [Finset.mul_sum,mul_add]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro e _
    simp only [mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    rw [two_mul]
    simp [w,c.property e]
  have he := sum_congr (s₁:=univ) rfl (fun i _ => congrArg (w i * ·) (h i))
  simp only [mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,sum_ite_eq,mem_univ,
    ite_true,← sum_mul,ht] at he
  by_contra hne
  unfold w at he
  cases hp : c.val p <;> cases hq : c.val q <;> simp [hp,hq] at he hne <;> omega

variable [Fintype F] [DecidableEq W]

theorem degree_union_left (G : Multi V E) (H : Multi W F) (x : V) :
    (G.union H).degree (.inl x) = G.degree x := by
  simp [degree,union,Fintype.sum_sum_type]

theorem degree_union_right (G : Multi V E) (H : Multi W F) (x : W) :
    (G.union H).degree (.inr x) = H.degree x := by
  simp [degree,union,Fintype.sum_sum_type]

theorem Factor.union {G : Multi V E} {H : Multi W F} (hg : G.Factor) (hh : H.Factor) :
    (G.union H).Factor := by
  rintro (i|j)
  · rw [degree_union_left,hg]
  rw [degree_union_right,hh]

theorem Open.glue {G : Multi V E} {H : Multi W F} {p q : V} {r s : W}
    (hg : G.Open p q) (hh : H.Open r s) : (G.glue H p q r s).Factor := by
  rintro (i|j)
  · simp only [Multi.glue,degree_add,degree_union_left,Sum.inl.injEq,reduceCtorEq,
      ite_false,add_zero]
    have := hg i
    omega
  simp only [Multi.glue,degree_add,degree_union_right,Sum.inr.injEq,reduceCtorEq,
      ite_false,add_zero]
  have := hh j
  omega

end Multi
end Poly.Coupling
