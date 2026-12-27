import Gap.PivotColor
import Gap.PivotRoute

/-! # Realizing prescribed endpoint parity from a pair of bits -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

lemma color_pattern (X : Wiring M G) (hx : x ∈ fiber k) (hy : y ∈ fiber k)
    (hc : ∀ v ∈ fiber k, (X.insideAt k v).card = 2) :
    ∃ D : X.Wire → Bool, ∀ i j : Bool, ∀ v ∈ fiber k,
      Even (marks X.a X.b (fiber k) (fun e => if D e then i else j) v) ↔
        (i = j ∨ (v = x ↔ v = y)) := by
  obtain ⟨D,hd⟩ := X.color hx hy
  refine ⟨D,?_⟩
  intro i j v hv
  have h := hd v
  obtain ⟨e,f,hn,he⟩ := card_eq_two.mp (hc v hv)
  change Missing.inner X.a X.b (fiber k) v = {e,f} at he
  simp only [marks,he,card_filter,sum_insert (by simpa using hn : e ∉ ({f} : Finset X.Wire)),
    sum_singleton] at h ⊢
  rw [← h]
  cases i <;> cases j <;> cases D e <;> cases D f <;> decide

lemma interior_test (X : Wiring M G) (k : Member M) (v : V) (e : X.Wire) :
    e ∈ X.insideAt k v ↔ e ∈ inc X.a X.b v ∧ e ∈ internals X.a X.b (fiber k) := by
  simp [insideAt,internals,Missing.inner]

lemma parity_match (X : Wiring M G) (k : Member M) (v : V) (C D : X.Wire → Bool)
    (h : ∀ e ∈ X.insideAt k v, C e = D e) :
    marks X.a X.b (fiber k) C v = marks X.a X.b (fiber k) D v := by
  simp only [marks]
  congr 1
  apply filter_congr
  intro e he
  rw [h e he]

end Gap.Ear.Wiring
