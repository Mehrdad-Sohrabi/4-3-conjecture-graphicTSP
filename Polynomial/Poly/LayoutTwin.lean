import Poly.LayoutPaths

/-! # The tree rooted at the copy opposite the selected mandatory vertex -/
namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def turn (w : Wood) (b : ℕ) : Wood :=
  (b,(List.range w.2.1.length).map fun i =>
    if i == b || i == w.1 then [b] else row w.2.1 i,w.2.2)

def directed (w : Wood) (b z : ℕ) : Wood :=
  if below w b z then w else turn w b

variable {α : Type} {e : α ↪ List Bool} {w : α → Wood} {b z : α → ℕ}

@[fun_prop] theorem turn_time (hw : ComputableInPolyTime w e EW)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun t => turn (w t) (b t)) e EW := by
  unfold turn EW ER EL
  fun_prop

@[fun_prop] theorem directed_time (hw : ComputableInPolyTime w e EW)
    (hb : ComputableInPolyTime b e encUnary) (hz : ComputableInPolyTime z e encUnary) :
    ComputableInPolyTime (fun t => directed (w t) (b t) (z t)) e EW := by
  unfold directed
  fun_prop

variable {V : Type} [DecidableEq V] {I : V → ℕ} {G F : SimpleGraph V}
    {a b z : V} {w : Wood} {p : Growth.Data}

theorem Growth.Fits.direct [Fintype V] (h : Growth.Fits I G F a p)
    (hbnd : ∀ i, I i < p.1.1.length) (hab : F.Adj a b) (z : V) :
    ∃ (B : Links.Tree V) (u : V), TreeRead I (directed (Growth.sweep p) (I b) (I z)) B ∧
      ((B.root = a ∧ u = b) ∨ (B.root = b ∧ u = a)) ∧
      B.parent u = B.root ∧ B.Below u z ∧
      (∀ v, v ≠ B.root → G.Adj v (B.parent v)) ∧
      (∀ i j, F.Adj i j → B.parent i = j ∨ B.parent j = i) := by
  have hf := h.sub
  obtain ⟨⟨g,r,d,h₁,h₂⟩,ht,hr,h₃,h₄⟩ := h.spans hbnd
  change r = a at hr
  subst r
  dsimp only at h₄
  let w := Growth.sweep p
  have hb := (h₄ a b hab).resolve_left (by rw [h₁]; exact hab.ne)
  let T : Links.Tree V := ⟨g,a,d,h₁,h₂⟩
  have tt : TreeRead I w T := ht
  unfold directed
  by_cases h : T.Below b z
  · rw [ite_eq_left ((tt.under b z).mpr h)]
    exact ⟨T,b,tt,.inl ⟨rfl,rfl⟩,hb,h,h₃,h₄⟩
  rw [ite_eq_right (mt (tt.under b z).mp h)]
  let q (v : V) := if v = b ∨ v = a then b else g v
  let f (v : V) := if v = b then 0 else if v = a then 1 else d v + 2
  have qfix : q b = b := by simp [q]
  have down (v) (hv : v ≠ b) : f (q v) < f v := by
    by_cases ha : v = a
    · simp [q,f,ha,hab.ne]
    rw [show q v = g v from ite_eq_right (by tauto)]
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
      have hp := ih (g v) (h₂ v hv') (fun h => hv (h.trans (T.parent_step _)))
      apply hp.trans
      have hu : B.parent v = g v := ite_eq_right (by tauto)
      rw [← hu]
      exact B.parent_step _
  have hr : TreeRead I (turn w (I b)) B := by
    refine ⟨tt.inj,tt.names,?_,rfl,?_⟩
    · intro x
      simpa [turn] using tt.bound x
    intro x
    unfold turn
    dsimp only
    rw [row_range _ (⟨_,tt.bound x⟩ : Fin w.2.1.length)]
    simp only [Bool.or_eq_true,beq_iff_eq,tt.root,tt.inj.eq_iff,tt.par]
    change (if x = b ∨ x = a then [I b] else [I (g x)]) = [I (q x)]
    unfold q
    split <;> rfl
  refine ⟨B,a,hr,.inr ⟨rfl,rfl⟩,show q a = b by simp [q],goes z h,?_,?_⟩
  · intro v hv
    change v ≠ b at hv
    by_cases hv' : v = a
    · subst v
      change G.Adj a (q a)
      simpa [q] using hf hab
    change G.Adj v (q v)
    rw [show q v = g v from ite_eq_right (by tauto)]
    exact h₃ v hv'
  have edge (i j : V) (he : F.Adj i j) (hp : g i = j) : q i = j ∨ q j = i := by
    by_cases hi : i = b
    · subst i
      rw [hb] at hp
      subst j
      exact .inr (by simp [q])
    have hi' : i ≠ a := by intro hh; subst i; exact he.ne (h₁.symm.trans hp)
    exact .inl ((show q i = g i from ite_eq_right (by tauto)).trans hp)
  exact fun i j he => (h₄ i j he).elim (edge i j he) (fun hh => (edge j i he.symm hh).symm)

end Poly.Layout
