import Gap.AdaptiveSingle

/-! # Separators of all paths between two ends

In a region outside a connected set D, deleting the distinguished
label a leaves a two-terminal path problem. If two vertices each
separate the ends, a third vertex cannot reach both separators
independently from the same side.
-/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP
open scoped Classical
variable {J : MGraph} {a : J.Edge} {D : Finset ℕ} {u v x y w : ℕ}

def permit (a : J.Edge) (D : Finset ℕ) (f : J.Edge) : Prop :=
  f ≠ a ∧ (J.ends f).1 ∉ D ∧ (J.ends f).2 ∉ D

def Route (a : J.Edge) (D : Finset ℕ) (x y : ℕ) : Prop :=
  x ∉ D ∧ y ∉ D ∧ J.Linked (permit a D) x y

lemma Route.flip (h : Route a D x y) : Route a D y x := ⟨h.2.1,h.1,h.2.2.symm⟩

lemma Route.join (h : Route a D x y) (k : Route a D y w) : Route a D x w :=
  ⟨h.1,k.2.1,h.2.2.trans k.2.2⟩

lemma Route.shrink {E : Finset ℕ} (h : Route a D x y) (hs : E ⊆ D) : Route a E x y :=
  ⟨fun he => h.1 (hs he),fun he => h.2.1 (hs he),MGraph.Linked.mono
    (fun _ hf => ⟨hf.1,fun he => hf.2.1 (hs he),fun he => hf.2.2 (hs he)⟩) h.2.2⟩

lemma Route.step (h : Route a D w x) {f : J.Edge} (hf : f ≠ a) (he : Joins f x y)
    (hy : y ∉ D) : Route a D w y := by
  have hh : permit a D f := by
    have := h.2.1
    refine ⟨hf,?_⟩
    rcases he with he|he <;> rw [he] <;> exact by grind
  have hl := MGraph.linked_ends hh
  refine ⟨h.1,hy,h.2.2.trans ?_⟩
  rcases he with he|he <;> rw [he] at hl
  · exact hl
  · exact hl.symm

lemma alternative (h : Route a D x y)
    (hu : ¬ Route a (insert u D) x y)
    (hvu : Route a (insert u D) v w) (huv : Route a (insert v D) u w) :
    Route a (insert u D) x w ∨ Route a (insert v D) x w := by
  by_contra! hn
  have hxu : x ≠ u := fun he => hn.2 (he.symm ▸ huv)
  have hxv : x ≠ v := fun he => hn.1 (he.symm ▸ hvu)
  let P (i) := Route a (insert u D) x i ∧ Route a (insert v D) x i
  have step (i j) (f : J.Edge) (hf : permit a D f) (he : Joins f i j) (hi : P i) : P j := by
    have hj : j ∉ D := by
      have hl := hf.2
      rcases he with he|he <;> rw [he] at hl <;> exact by grind
    have h₁ : j ≠ u := by
      rintro rfl
      exact hn.2 ((hi.2.step hf.1 he huv.1).join huv)
    have h₂ : j ≠ v := by
      rintro rfl
      exact hn.1 ((hi.1.step hf.1 he hvu.1).join hvu)
    exact ⟨hi.1.step hf.1 he (by simp [h₁,hj]),hi.2.step hf.1 he (by simp [h₂,hj])⟩
  have hx : P x := by
    have hh := h.1
    exact ⟨⟨by simp [hh,hxu],by simp [hh,hxu],MGraph.Linked.refl _ _⟩,
      ⟨by simp [hh,hxv],by simp [hh,hxv],MGraph.Linked.refl _ _⟩⟩
  have along (f) (hf : permit a D f) : P (J.ends f).1 ↔ P (J.ends f).2 :=
    ⟨step _ _ f hf (.inl rfl),step _ _ f hf (.inr rfl)⟩
  exact hu (((MGraph.Linked.iff_of_forall along h.2.2).mp hx).1)

def Touch (J : MGraph) (U : Finset ℕ) (u : ℕ) :=
  u ∉ U ∧ ∃ v ∈ U, ∃ f : J.Edge, Joins f u v

/-- Vertex connectivity expressed by the boundary of a region with
a vertex strictly outside its closed neighbourhood. -/
def ThreeConnected (J : MGraph) : Prop :=
  ∀ U : Finset ℕ, U ⊆ J.verts.toFinset → U.Nonempty →
    (∃ c ∈ J.verts, c ∉ U ∧ ¬Touch J U c) →
    ∃ i j k, Touch J U i ∧ Touch J U j ∧ Touch J U k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

lemma no_three (h : Route a D x y) (U : Finset ℕ) (hu : ∀ i, Touch J U i →
    (¬ Route a (insert i D) x y) ∧
    ((∀ j, Touch J U j → i ≠ j → Route a (insert j D) i w) ∨
      i = x ∧ ∀ j, Touch J U j → Route a (insert j D) y w))
    (h3 : ∃ i j k, Touch J U i ∧ Touch J U j ∧ Touch J U k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    False := by
  let L (i) := Route a (insert i D) x w
  let R (i) := Route a (insert i D) y w
  have excl (i) (hi : Touch J U i) (hl : L i) (hr : R i) : False :=
    (hu _ hi).1 (hl.join hr.flip)
  have pair (i j) (hi : Touch J U i) (hj : Touch J U j) (hn : i ≠ j)
      (h₁ : ∀ k, Touch J U k → i ≠ k → Route a (insert k D) i w)
      (h₂ : ∀ k, Touch J U k → j ≠ k → Route a (insert k D) j w) :
      (L i ∨ L j) ∧ (R i ∨ R j) :=
    ⟨alternative h (hu _ hi).1 (h₂ _ hi hn.symm) (h₁ _ hj hn),
      alternative h.flip (fun hr => (hu _ hi).1 hr.flip) (h₂ _ hi hn.symm) (h₁ _ hj hn)⟩
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := h3
  have a₁ := (hu _ hi).2
  have a₂ := (hu _ hj).2
  have a₃ := (hu _ hk).2
  have b₁ := pair _ _ hi hj hij
  have b₂ := pair _ _ hi hk hik
  have b₃ := pair _ _ hj hk hjk
  have c₁ := excl _ hi
  have c₂ := excl _ hj
  have c₃ := excl _ hk
  grind

end Gap.Adaptive.Peripheral
