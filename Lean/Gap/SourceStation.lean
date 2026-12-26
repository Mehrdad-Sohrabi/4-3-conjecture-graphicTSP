import Gap.CircleStem

/-! A remaining vertex sees exactly its old labels after an expansion
elsewhere. Every old route between its incidences remains available. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Circle.Stem
open scoped Classical

structure Station {V E X D : Type} (a b : E → V) (v : V) (l r : D → X) (x : X)
    (j : E → D) : Prop where
  left : ∀ e, l (j e) = x ↔ a e = v
  right : ∀ e, r (j e) = x ↔ b e = v
  cover : ∀ d, l d = x ∨ r d = x → ∃ e, j e = d
  route : ∀ e f i k, Touch a b v e i → Touch a b v f k → Outside a b v i k →
    ∃ u w, Touch l r x (j e) u ∧ Touch l r x (j f) w ∧ Outside l r x u w

namespace Station
variable {V E X D Y F : Type} {a b : E → V} {v u : V} {l r : D → X} {x : X}
    {j : E → D} {A B : F → Y} {y : Y} {k : D → F}

theorem refl (a b : E → V) (v : V) : Station a b v a b v id :=
  ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun d _ => ⟨d,rfl⟩,fun _ _ i k h₁ h₂ h₃ => ⟨i,k,h₁,h₂,h₃⟩⟩

theorem trans (h : Station a b v l r x j) (g : Station l r x A B y k) :
    Station a b v A B y (k ∘ j) := by
  refine ⟨fun e => (g.left _).trans (h.left e),fun e => (g.right _).trans (h.right e),?_,?_⟩
  · intro d hd
    obtain ⟨e,rfl⟩ := g.cover d hd
    rw [g.left,g.right] at hd
    obtain ⟨f,rfl⟩ := h.cover e hd
    exact ⟨f,rfl⟩
  intro e f i w h₁ h₂ h₃
  obtain ⟨i,w,he,hf,ho⟩ := h.route e f i w h₁ h₂ h₃
  exact g.route _ _ i w he hf ho

theorem split [Fintype V] [DecidableEq V] (a b : E → V) (P : E → Bool) (hu : u ≠ v) :
    Station a b u (start v P a) (stop v P b) (some u) some := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e; simp only [start,move];split_ifs <;> grind
  · intro e; simp only [stop,move];split_ifs <;> grind
  · rintro (_|d) hd
    · simp [start,stop,hu.symm] at hd
    exact ⟨d,rfl⟩
  intro e f i z hie hjf hout
  let w (d : E) (x : V) := if x = v ∧ P d then none else some x
  have hm (d : E) (x : V) (h : Touch a b u d x) :
      Touch (start v P a) (stop v P b) (some u) (some d) (w d x) := by
    unfold Touch at h
    simp only [Touch,start,stop,move,w]
    split_ifs <;> grind
  refine ⟨_,_,hm _ _ hie,hm _ _ hjf,?_⟩
  intro S hS
  have hstem : none ∈ S ↔ some v ∈ S := hS none (by simp [start]) (by simp [stop,hu.symm])
  let T := univ.filter fun i => some i ∈ S
  have ht (d : E) (x : V) : w d x ∈ S ↔ x ∈ T := by
    simp only [w,T,mem_filter,mem_univ,true_and]
    split
    · rename_i h; rw [h.1]; exact hstem
    · rfl
  rw [ht,ht]
  apply hout
  intro d ha hb
  rw [← ht d,← ht d]
  apply hS (some d) <;> simp only [start,stop,move] <;> split_ifs <;> grind

end Station
end Gap.Source
