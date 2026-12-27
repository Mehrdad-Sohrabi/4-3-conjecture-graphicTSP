import Gap.Pivot

/-! # Two colours on the physical arcs of a circle -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

variable (X)

lemma switch {k : Member M} {e : X.Wire} (he : X.endpoints.joins e x y)
    (hx : x ∈ fiber k) (hy : y ∈ fiber k) (D : X.Wire → Bool) (v : V) :
    Even (marks X.a X.b (fiber k) (fun f => if f = e then !(D f) else D f) v) ↔
      (Even (marks X.a X.b (fiber k) D v) ↔ (v = x ↔ v = y)) := by
  let U := X.insideAt k v
  have hm : e ∈ U ↔ v = x ∨ v = y := by
    simp only [U,Missing.inner,inc,mem_filter,mem_univ,true_and]
    change X.a e = x ∧ X.b e = y ∨ X.a e = y ∧ X.b e = x at he
    grind
  have hn : x ≠ y := by
    have := (X.physical e).ne
    change X.a e = x ∧ X.b e = y ∨ X.a e = y ∧ X.b e = x at he
    grind
  simp only [marks,card_filter]
  change Even (∑ f ∈ U, if (if f = e then !(D f) else D f) then 1 else 0) ↔
    (Even (∑ f ∈ U, if D f then 1 else 0) ↔ (v = x ↔ v = y))
  by_cases h : e ∈ U
  · rw [← add_sum_erase _ _ h,← add_sum_erase U (fun f => if D f then 1 else 0) h]
    have hh := hm.mp h
    have hz : ∀ f ∈ U.erase e, f ≠ e := fun _ hf => (mem_erase.mp hf).1
    rw [sum_congr (s₁:=U.erase e) rfl (g:=fun f => if D f then 1 else 0)
      (fun f hf => by rw [ite_eq_right (hz f hf)])]
    have hne : ¬ (v = x ↔ v = y) := by grind
    cases D e <;> simp [hne,Nat.even_add, -Nat.not_even_iff_odd]
  have hz : ∀ f ∈ U, f ≠ e := fun _ hf h' => h (h' ▸ hf)
  rw [sum_congr (s₁:=U) rfl (g:=fun f => if D f then 1 else 0)
    (fun f hf => by rw [ite_eq_right (hz f hf)])]
  have hh : (v = x ↔ v = y) := iff_of_false (fun hx => h (hm.mpr (.inl hx))) (fun hy => h (hm.mpr (.inr hy)))
  rw [iff_true_intro hh,iff_true]

lemma color (hx : x ∈ fiber k) (hy : y ∈ fiber k) :
    ∃ D : X.Wire → Bool, ∀ v, Even (marks X.a X.b (fiber k) D v) ↔ (v = x ↔ v = y) := by
  have h := Contraction.same.mp ((mem_fiber.mp hx).trans (mem_fiber.mp hy).symm)
  clear hy
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨fun _ => false,by simp [marks]⟩
  | @tail i j h he ih =>
    obtain ⟨D,hD⟩ := ih
    have hi : i ∈ fiber k := mem_fiber.mpr ((Contraction.same.mpr
      (by rw [SimpleGraph.reachable_iff_reflTransGen];exact h)).symm.trans (mem_fiber.mp hx))
    have hj := mem_fiber.mpr ((internal.mp he).2.symm.trans (mem_fiber.mp hi))
    obtain ⟨e,he'⟩ := X.kept he
    refine ⟨_,fun v => (X.switch he' hi hj D v).trans ?_⟩
    rw [hD]
    tauto

end Gap.Ear.Wiring
