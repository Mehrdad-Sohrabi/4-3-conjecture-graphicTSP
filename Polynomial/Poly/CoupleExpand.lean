import Poly.CoupleJoin

/-!
# Subdivision of selected and absent edges

Each subdivision adds one vertex. A subdivision of a selected edge adds
one selected edge and no component. On an absent edge, it creates one
isolated vertex and adds no selected edge. These statements are for the
actual labelled multigraphs, including loops and parallel edges.
-/
namespace Poly.Coupling.Multi
open Finset
variable {V E W D : Type} (M : Multi V E)

def missing : Multi (Option V) E := ⟨some ∘ M.a,some ∘ M.b⟩

def selected [DecidableEq E] (e : E) : Multi (Option V) (Option E) :=
  let H : Multi (Option V) E :=
    ⟨some ∘ M.a,fun i => if i = e then none else some (M.b i)⟩
  H.add none (some (M.b e))

def missingEquiv : M.missing.Coloring ≃ M.Coloring × Bool where
  toFun c := (⟨fun i => c.val (some i),c.property⟩,c.val none)
  invFun p := ⟨fun i => i.elim p.2 p.1.val,p.1.property⟩
  left_inv c := by apply Subtype.ext;funext i;cases i <;> rfl
  right_inv _ := rfl

def selectedEquiv [DecidableEq E] (e : E) : (M.selected e).Coloring ≃ M.Coloring where
  toFun c := ⟨fun i => c.val (some i),by
    intro i
    have h := c.property (some i)
    by_cases hi : i = e
    · subst i
      have hn : c.val none = c.val (some (M.b e)) := c.property none
      simpa [selected,add,hn] using h
    simpa [selected,add,hi] using h⟩
  invFun c := ⟨fun i => i.elim (c.val (M.b e)) c.val,by
    intro i
    cases i with
    | none => rfl
    | some i =>
      by_cases hi : i = e
      · subst i
        simpa [selected,add] using c.property e
      simpa [selected,add,hi] using c.property i⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact (c.property none).symm
    | some => rfl
  right_inv _ := rfl

theorem missing_count [Finite V] : M.missing.count = M.count + 1 := by
  apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
  change 2^M.missing.count = 2^(M.count + 1)
  rw [pow_succ,← color_count,← color_count,Nat.card_congr M.missingEquiv,
    Nat.card_prod,show Nat.card Bool = 2 by simp]

theorem selected_count [Finite V] [DecidableEq E] (e : E) : (M.selected e).count = M.count := by
  apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
  change 2^(M.selected e).count = 2^M.count
  rw [← color_count,← color_count,Nat.card_congr (M.selectedEquiv e)]

theorem Factor.card [Fintype V] [Fintype E] [DecidableEq V] {M : Multi V E}
    (h : M.Factor) : Fintype.card E = Fintype.card V := by
  have ht : ∑ i, M.degree i = 2 * Fintype.card V := by simp [h _,mul_comm]
  unfold degree at ht
  rw [sum_comm] at ht
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    smul_eq_mul,mul_one] at ht
  omega

theorem more (α : Type) [Fintype α] : Nat.card (Option α) = Nat.card α + 1 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]

/-- A sequence of subdivisions, indexed by total and selected counts. -/
inductive Expansion : {W D : Type} → Multi W D → (V → W) → ℕ → ℕ → Prop
  | nil : Expansion M id 0 0
  | off {W D : Type} [Fintype W] [Fintype D] {H : Multi W D} {f : V → W} {s t : ℕ}
      (h : Expansion H f s t) : Expansion H.missing (some ∘ f) (s+1) t
  | on {W D : Type} [Fintype W] [Fintype D] [DecidableEq D] {H : Multi W D} {f : V → W} {s t : ℕ}
      (h : Expansion H f s t) (e : D) : Expansion (H.selected e) (some ∘ f) (s+1) (t+1)

theorem Expansion.formula
    {M : Multi V E} {H : Multi W D} {f : V → W} {s t : ℕ}
    (h : M.Expansion H f s t) :
    Nat.card W = Nat.card V + s ∧
    Nat.card D = Nat.card E + t ∧
    H.count + t = M.count + s := by
  induction h with
  | nil => simp
  | off h ih =>
    simp only [more,missing_count]
    omega
  | on h e ih =>
    simp only [more,selected_count]
    omega

end Poly.Coupling.Multi
