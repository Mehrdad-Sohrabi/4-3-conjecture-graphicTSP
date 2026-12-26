import Gap.EarLayerForest

/-! # Root at the copy opposite a fixed mandatory member -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E}
  {F G : SimpleGraph V} {a b z : V}

theorem rooted_pair (hg : G.Connected) (hf : F ≤ G) (ha : Forest.Acyclic F)
    (hab : F.Adj a b) :
    ∃ (B : Links.Tree V) (u : V), ((B.root = a ∧ u = b) ∨ (B.root = b ∧ u = a)) ∧
      B.parent u = B.root ∧ B.Below u z ∧
      (∀ v, v ≠ B.root → G.Adj v (B.parent v)) ∧
      (∀ i j, F.Adj i j → B.parent i = j ∨ B.parent j = i) := by
  obtain ⟨p,d,h₁,h₂,h₃,h₄⟩ := extend_forest hg hf ha a
  have hb := (h₄ a b hab).resolve_left (by rw [h₁]; exact hab.ne)
  let T : Links.Tree V := ⟨p,a,d,h₁,h₂⟩
  by_cases h : T.Below b z
  · exact ⟨T,b,.inl ⟨rfl,rfl⟩,hb,h,h₃,h₄⟩
  let q (v : V) := if v = b ∨ v = a then b else p v
  let f (v : V) := if v = b then 0 else if v = a then 1 else d v + 2
  have qfix : q b = b := by simp [q]
  have down (v) (hv : v ≠ b) : f (q v) < f v := by
    by_cases ha : v = a
    · simp [q,f,ha,hab.ne]
    rw [show q v = p v from ite_eq_right (by tauto)]
    have := h₂ v ha
    unfold f
    split_ifs <;> omega
  let B : Links.Tree V := ⟨q,b,f,qfix,down⟩
  have goes (v : V) (hv : ¬T.Below b v) : B.Below a v := by
    induction v using WellFounded.induction (measure d).wf with
    | h v ih =>
      by_cases hv' : v = a
      · subst v; exact B.refl _
      have hvb : v ≠ b := fun he => hv ⟨0,he⟩
      have hp := ih (p v) (h₂ v hv') (fun h => hv (h.trans (T.parent_step _)))
      apply hp.trans
      have hu : B.parent v = p v := ite_eq_right (by tauto)
      rw [← hu]
      exact B.parent_step _
  refine ⟨B,a,.inr ⟨rfl,rfl⟩,show q a = b by simp [q],goes z h,?_,?_⟩
  · intro v hv
    change v ≠ b at hv
    by_cases hv' : v = a
    · subst v
      change G.Adj a (q a)
      simpa [q] using hf hab
    change G.Adj v (q v)
    rw [show q v = p v from ite_eq_right (by tauto)]
    exact h₃ v hv'
  have edge (i j : V) (he : F.Adj i j) (hp : p i = j) : q i = j ∨ q j = i := by
    by_cases hi : i = b
    · subst i
      rw [hb] at hp
      subst j
      exact .inr (by simp [q])
    have hi' : i ≠ a := by intro hh; subst i; exact he.ne (h₁.symm.trans hp)
    exact .inl ((show q i = p i from ite_eq_right (by tauto)).trans hp)
  exact fun i j he => (h₄ i j he).elim (edge i j he) (fun hh => (edge j i he.symm hh).symm)

end Gap.Ear.Layer
