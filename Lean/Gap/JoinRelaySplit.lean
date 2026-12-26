import Gap.JoinRelay

/-! # Retaining the outside connections at the parent of a grouped pair -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Circle.Stem
open scoped Classical
variable {X D Y F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {a b : D → X} {x : X} {l r : F → Y} {y : Y} {j : D ↪ F} {T : Finset D}

def keepStem (j : D ↪ F) : Option D ↪ Option F :=
  ⟨Option.map j,by rintro (_|e) (_|f) <;> simp⟩

omit [Fintype D] [Fintype F] in
theorem Station.lift_split (h : Station a b x l r y j)
    (ha : ∀ e, a e ≠ b e) (hl : ∀ f, l f ≠ r f) (T : Finset D) :
    Station (start x (picked T) a) (stop x (picked T) b) (some x)
      (start y (picked (T.image j)) l) (stop y (picked (T.image j)) r)
        (some y) (keepStem j) := by
  have hj (e : Option D) : keepStem j e = e.map j := rfl
  have hp (e) : picked (T.image j) (j e) = picked T e := by simp [picked]
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|e)
    · simp [hj,start]
    simp only [hj,Option.map_some,start,move,hp,h.left]
    split <;> simp [h.left]
  · rintro (_|e)
    · simp [hj,stop]
    simp only [hj,Option.map_some,stop,move,hp,h.right]
    split <;> simp [h.right]
  · rintro (_|f) hf
    · exact ⟨none,rfl⟩
    obtain ⟨e,rfl⟩ := h.cover f (by simp only [start,stop,move] at hf; grind)
    exact ⟨some e,rfl⟩
  have lift (e i) (he : Touch (start x (picked T) a) (stop x (picked T) b) (some x) e i) :
      ∃ u, Touch (start y (picked (T.image j)) l) (stop y (picked (T.image j)) r)
          (some y) (keepStem j e) u ∧
        ((i = none ∧ u = none) ∨ ∃ d z v, Touch a b x d z ∧ Touch l r y (j d) v ∧
            i = some z ∧ u = some v) := by
    cases e with
    | none =>
      have hi : i = none := by symm; simpa [Touch,start,stop] using he
      exact ⟨none,Or.inr ⟨rfl,rfl⟩,.inl ⟨hi,rfl⟩⟩
    | some e =>
      have hne := ha e
      have hn := hl (j e)
      simp only [Touch,start,stop,move] at he
      obtain ⟨z,hz,hz'⟩ : ∃ z, Touch a b x e z ∧ i = some z := by unfold Touch; grind
      obtain ⟨v,hv⟩ := h.far hz
      refine ⟨some v,?_,.inr ⟨e,z,v,hz,hv,hz',rfl⟩⟩
      simp only [Touch,hj,Option.map_some,start,stop,move,hp,h.left,h.right]
      unfold Touch at hz hv
      have := h.left e
      have := h.right e
      grind
  intro e f i z he hf ho
  obtain ⟨u,hu,hi⟩ := lift _ _ he
  obtain ⟨v,hv,hz⟩ := lift _ _ hf
  refine ⟨u,v,hu,hv,?_⟩
  intro S hS
  obtain ⟨U,hU,h₀,hc⟩ := h.lift_colour ha hl S hS
  have := ho U hU
  grind

end Gap.Source
