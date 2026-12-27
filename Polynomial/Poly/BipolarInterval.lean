import Poly.BipolarResult
import Poly.LayoutAdjacency
namespace Poly.Pathway
open Poly.Layout Poly.Trim Gap Gap.Links Gap.Separation Finset
variable {V E : Type} [DecidableEq V] {L : Ends V E} {u v w : V} {A : Finset E} {e : E}

/- The following interval invariant and its two extensions are
adapted from Gap.SeparationCycle for the executable sweep. -/
/-- A path to be extended at its two extremal vertices in the order f. -/
structure Interval (L : Ends V E) (f : V → ℕ) (A : Finset E) (u v : V) : Prop where
  path : Path L A u v
  lt : f v < f u
  bounds : ∀ i, degree L A i ≠ 0 → f v ≤ f i ∧ f i ≤ f u

theorem beginInterval {f : V → ℕ} (hj : L.joins e u v) (hlt : f v < f u) :
    Interval L f {e} u v := by
  refine ⟨Path.single (by grind) hj,hlt,?_⟩
  intro i hi
  by_cases h : i = u ∨ i = v
  · rcases h with rfl | rfl <;> omega
  · exfalso
    apply hi
    have h' : ¬ (L.a e = i ∨ L.b e = i) := by unfold Ends.joins at hj; grind
    simp [degree, not_or.mp h']

section
variable [DecidableEq E] {f : V → ℕ}
theorem Interval.higher (p : Interval L f A u v)
    (hj : L.joins e w u) (hlt : f u < f w) :
    e ∉ A ∧ Interval L f (insert e A) w v := by
  have hw : degree L A w = 0 := by
    by_contra h
    exact hlt.not_ge (p.bounds w h).2
  obtain ⟨he,q⟩ := p.path.cons hw hj
  refine ⟨he,q,p.lt.trans hlt,?_⟩
  intro i hi
  by_cases h : i = w
  · subst i; exact ⟨(p.lt.trans hlt).le,le_rfl⟩
  have hi' : degree L A i ≠ 0 := by
    by_cases hu : i = u
    · simp [hu,p.path.first]
    simpa [degree_insert he hj,h,hu] using hi
  obtain ⟨h₁,h₂⟩ := p.bounds i hi'
  exact ⟨h₁,h₂.trans hlt.le⟩

theorem Interval.lower (p : Interval L f A u v)
    (hj : L.joins e w v) (hlt : f w < f v) :
    e ∉ A ∧ Interval L f (insert e A) u w := by
  have hw : degree L A w = 0 := by
    by_contra h
    exact hlt.not_ge (p.bounds w h).1
  obtain ⟨he,q⟩ := p.path.symm.cons hw hj
  refine ⟨he,q.symm,hlt.trans p.lt,?_⟩
  intro i hi
  by_cases h : i = w
  · subst i; exact ⟨le_rfl,(hlt.trans p.lt).le⟩
  have hi' : degree L A i ≠ 0 := by
    by_cases hv : i = v
    · simp [hv,p.path.last]
    simpa [degree_insert he hj,h,hv] using hi
  obtain ⟨h₁,h₂⟩ := p.bounds i hi'
  exact ⟨hlt.le.trans h₁,h₂⟩

end

theorem ends_pos {d : E} (hd : d ∈ A) :
    degree L A (L.a d) ≠ 0 ∧ degree L A (L.b d) ≠ 0 :=
  ⟨degree_pos hd (show L.joins d (L.a d) (L.b d) from .inl ⟨rfl,rfl⟩),
    degree_pos hd (show L.joins d (L.b d) (L.a d) from .inr ⟨rfl,rfl⟩)⟩

theorem incident {i : V} (hi : degree L A i ≠ 0) :
    ∃ d ∈ A, L.a d = i ∨ L.b d = i := by
  obtain ⟨d,hd⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
  exact ⟨_,mem_filter.mp hd⟩

end Poly.Pathway
