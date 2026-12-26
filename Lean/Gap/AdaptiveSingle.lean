import Gap.AdaptiveSourceRim

/-! # A source path with a fixed sink

If the kernel outside the source contains no induced rim through c,
the first path alone always gives the required saving. The bottom
level is empty and no second path or turn data are needed.
-/
noncomputable section
namespace Gap.Adaptive.Levels
open Finset Labelled GraphicTSP Terminal
open scoped Classical
variable {V E X : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {s r t : V} {L : Levels G t E} {J : MGraph} {φ : E → J.Edge}
variable {b : J.Edge} {S : Finset ℕ} {z c : ℕ}

structure Single (L : Levels G t E) (J : MGraph) (φ : E → J.Edge) (X : Type) where
  src : Line L L.top
  vacant : ∀ v, L.height v ≠ L.bottom
  last : L.lower t = ∅
  rest : ∀ v, v ≠ t → L.height v ≠ L.top →
    (L.lower v).card = 1 ∨ (L.lower v).card = 2
  C : X → Turn J
  meet : X → L.At L.top
  first : ∀ v, L.height v = L.top → (L.lower v).card ≤ 1
  straight : ∀ v, L.height v = L.top → (L.lower v).card = 0 →
    ∀ e ∈ L.across v, ∀ f ∈ L.across v, φ e = φ f
  spare : ∀ x, ∃ e, L.lower (meet x).val = {e} ∧ φ e = (C x).spare

namespace Single
variable (P : Single L J φ X) (u : X)

/-- The stationary turn has a constant contribution, canceled by
the constant adjustment to the baseline. -/
def expand : Subdivision L J φ X Unit where
  src := P.src
  dst := {
    pos := fun _ => 0
    last := 0
    bounded := fun v hv => (P.vacant v hv).elim
    inj := fun v _ hv => (P.vacant v hv).elim
    step := fun v hv => (P.vacant v hv).elim
    label := fun v hv => (P.vacant v hv).elim }
  last := P.last
  rest v hv ht _ := P.rest v hv ht
  C := P.C
  D := fun _ => P.C u
  meet := P.meet
  fork := fun _ => t
  destination _ := .inr ⟨rfl,P.vacant⟩
  stationary _ _ _ := rfl
  first := P.first
  straight := P.straight
  finalPair v hv := (P.vacant v hv).elim
  spare := P.spare
  pair _ hv := (P.vacant t hv).elim

theorem saving (h : Primitive J) (hs : SimpleStars J) (hb : Joins b z c)
    (H : InducedRim J S) (hz : z ∈ S) (hc : c ∉ S) (ha : CoversSpares P.C b S)
    (hn : ¬∃ T, Disjoint S T ∧ c ∈ T ∧ InducedRim J T) :
    Saving (P.expand u).variations :=
  saving_source h u () ((H.alternative ha h hs hb hz hc).resolve_right hn)

theorem two_terminal (h : Primitive J) (hs : SimpleStars J) (hb : Joins b z c)
    (H : InducedRim J S) (hz : z ∈ S) (hc : c ∉ S) (ha : CoversSpares P.C b S)
    (hn : ¬∃ T, Disjoint S T ∧ c ∈ T ∧ InducedRim J T)
    (hi : (P.expand u).TwoIncidences s b) :
    ∃ a o, Tour G a ∧ OpenTour G s t o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (P.saving u h hs hb H hz hc ha hn).two_terminal ((P.expand u).two_completion hi)

theorem three_terminal (h : Primitive J) (hs : SimpleStars J)
    {spoke : Fin 3 → J.Edge} (hb : Joins (spoke 2) z c)
    (H : InducedRim J S) (hz : z ∈ S) (hc : c ∉ S) (ha : CoversSpares P.C (spoke 2) S)
    (hn : ¬∃ T, Disjoint S T ∧ c ∈ T ∧ InducedRim J T)
    (hi : (P.expand u).ThreeIncidences s r spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (P.saving u h hs hb H hz hc ha hn).three_terminal ((P.expand u).three_completion hi)
    hsr hst hrt

end Single
end Gap.Adaptive.Levels
