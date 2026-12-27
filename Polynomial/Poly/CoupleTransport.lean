import Poly.CoupleLaw

/-! # Invariance of greedy coupling under relabeling

The relabeling law includes order, multiplicity and malformed lists.
This permits computing on binary identifiers and reading back the selected
objects without asking for a decoder for their source type.
-/

namespace Poly.Coupling
variable {α β σ α' β' σ' : Type} [DecidableEq σ] [DecidableEq σ']

def relabel (f : α → α') (x : Cell α) : Cell α' := ⟨f x.value,x.mass⟩

theorem relabel_spend (f : α → α') (x : Cell α) (xs : Rows α) (m : Nat) :
    spend (relabel f x) (xs.map (relabel f)) m = (spend x xs m).map (relabel f) := by
  by_cases h : x.mass ≤ m <;> simp [spend,relabel,h]

theorem relabel_probe (right : β → σ) (r : β' → σ') (g : β → β') (s : σ) (t : σ')
    (hc : ∀ y, r (g y) = t ↔ right y = s) (ys : Rows β) :
    probe r t (ys.map (relabel g)) =
      ((probe right s ys).1.map (fun p => (relabel g p.1,p.2.map (relabel g))),
      (probe right s ys).2) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,probe,probe,ih]
    rw [show (relabel g y).value = g y.value from rfl]
    by_cases hy : right y.value = s
    · rw [ite_eq_left ((hc _).mpr hy),ite_eq_left hy]
      rfl
    rw [ite_eq_right (mt (hc _).mp hy),ite_eq_right hy]
    dsimp only
    cases (probe right s ys).1 <;> rfl

theorem relabel_run (left : α → σ) (right : β → σ) (l : α' → σ') (r : β' → σ')
    (f : α → α') (g : β → β') (hc : ∀ x y, r (g y) = l (f x) ↔ right y = left x)
    (n : Nat) (xs : Rows α) (ys : Rows β) :
    (run l r n (xs.map (relabel f)) (ys.map (relabel g))).rows =
      (run left right n xs ys).rows.map (relabel (Prod.map f g)) := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons,run,run,show (relabel f x).value = f x.value from rfl,
        relabel_probe right r g (left x.value) _ (hc x.value)]
      cases probe right (left x.value) ys with
      | mk p k =>
        cases p with
        | none => rfl
        | some pair =>
          obtain ⟨y,zs⟩ := pair
          simp only [Option.map_some,relabel_spend,ih,List.map_cons]
          rfl

theorem relabel_couple (left : α → σ) (right : β → σ) (l : α' → σ') (r : β' → σ')
    (f : α → α') (g : β → β') (hc : ∀ x y, r (g y) = l (f x) ↔ right y = left x)
    (p : Law α) (q : Law β) :
    couple l r (p.map f) (q.map g) = (couple left right p q).map (Prod.map f g) := by
  have h {γ δ : Type} (u : Law γ) (v : γ → δ) (d : Nat) :
      scale d (u.map v).cells = (scale d u.cells).map (relabel v) := by
    simp [Law.map,scale,relabel,Function.comp_def]
  simp only [couple,evaluate,greedy,h,List.length_map,relabel_run left right l r f g hc]
  rfl

end Poly.Coupling
