import Gap.AdaptiveInterior

/-! # Strict bounds with subdivided paths on both sides

Both vertex sets are checked at the kernel level. The orientation and
reservation accounting use the physical graph. Cubicity is required
only where two exits are possible, so the degree-two interiors of the
moving paths are permitted.
-/
noncomputable section
namespace Gap.Adaptive.Levels.Subdivision
open Finset Labelled GraphicTSP Terminal
open scoped Classical
variable {V E X Y : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {s r t : V} {L : Levels G t E} {J : MGraph} {φ : E → J.Edge}
variable (F : Subdivision L J φ X Y)

def needsThree (v : V) : Prop :=
  (L.height v = L.top ∧ (L.lower v).card = 1) ∨
  (∃ y, v = F.fork y ∧ v ≠ t) ∨ (L.lower v).card = 2

theorem needs_of_two (x : X) (y : Y) (v : V) (hv : (exits (F.tail x y) v).card = 2) :
    F.needsThree v := by
  by_cases ht : L.height v = L.top
  · left
    rw [F.source_exits x y ht] at hv
    have := F.first v ht
    exact ⟨ht,by split at hv <;> omega⟩
  by_cases hb : L.height v = L.bottom
  · rw [F.sink_exits x y hb] at hv
    exact Or.inr (Or.inl ⟨y,by split at hv <;> grind,fun he => L.t_bottom (he ▸ hb)⟩)
  rw [F.fixed x y ht hb] at hv
  exact Or.inr (Or.inr hv)

def TwoIncidences (s : V) (dummy : J.Edge) : Prop :=
  ∀ v, let S := inc (aug L.a t) (aug L.b s) v
    Fibre J (aug φ dummy) S ∧ (F.needsThree v → S.card = 3)

def ThreeIncidences (s r : V) (spoke : Fin 3 → J.Edge) : Prop :=
  let S := inc (Hub.src L.a) (Hub.dst L.b s r t)
  (∀ v, Fibre J (Sum.elim φ spoke) (S v)) ∧
    (∀ v, F.needsThree v → (S (some v)).card = 3)

theorem two_completion {dummy : J.Edge} (h : F.TwoIncidences s dummy) :
    TwoCompletion (F.variations) s dummy := by
  intro x y v
  change Fibre J _ (inc (aug (F.tail x y) t) (aug (F.head x y) s) v) ∧
    ((exits (F.tail x y) v).card = 2 →
      (inc (aug (F.tail x y) t) (aug (F.head x y) s) v).card = 3)
  have he : inc (aug (F.tail x y) t) (aug (F.head x y) s) v = inc (aug L.a t) (aug L.b s) v := by
    ext e
    rw [inc,inc,mem_filter,mem_filter]
    cases e with
    | none => rfl
    | some e =>
      have := F.edge x y e
      simp only [aug]
      grind
  rw [he]
  exact ⟨(h v).1,fun hc => (h v).2 (F.needs_of_two x y v hc)⟩

theorem three_completion {spoke : Fin 3 → J.Edge} (h : F.ThreeIncidences s r spoke) :
    ThreeCompletion (F.variations) s r spoke := by
  intro x y
  have he : inc (Hub.src (F.tail x y)) (Hub.dst (F.head x y) s r t) =
      inc (Hub.src L.a) (Hub.dst L.b s r t) := by
    funext v
    ext e
    rw [inc,inc,mem_filter,mem_filter]
    cases e with
    | inr e => rfl
    | inl e =>
      have := F.edge x y e
      simp only [Hub.src,Hub.dst,Sum.elim_inl,Function.comp_apply]
      grind
  dsimp only [variations,order]
  rw [he]
  exact ⟨h.1,fun v hc => h.2 v (F.needs_of_two x y v hc)⟩

/-- Section 8, equation (3), allowing arbitrary subdivisions of both
moving paths in the static layout. -/
theorem two_terminal (h : Primitive J) (hs : SimpleStars J)
    {b : J.Edge} (ha : F.TwoIncidences s b) (hc : CyclePair F.C F.D b) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (saving_cycles (A := F.variations) h hs hc).two_terminal (F.two_completion ha)

/-- Section 8, equation (4), with the three spokes completed at a hub. -/
theorem three_terminal (h : Primitive J) (hs : SimpleStars J)
    {spoke : Fin 3 → J.Edge} (ha : F.ThreeIncidences s r spoke)
    (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) (hc : CyclePair F.C F.D (spoke 2)) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (saving_cycles (A := F.variations) h hs hc).three_terminal (F.three_completion ha) hsr hst hrt

end Gap.Adaptive.Levels.Subdivision
