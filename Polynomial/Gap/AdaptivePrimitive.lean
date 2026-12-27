import Gap.AdaptiveDisjoint

/-! # Strict terminal bounds for disjoint induced cycles

All the matching data are constructed. The inputs describe only
the kernel, the static layout and which turns represent the spares.
No restrictions on the parities of the cycles or chains appear.
-/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Terminal
open scoped Classical

variable {J : MGraph} {b : J.Edge} {X Y : Type}
    {C : X → Turn J} {D : Y → Turn J}

/-- Every spare other than the common label is available as a turn. -/
def CoversSpares (C : X → Turn J) (b : J.Edge) (S : Finset ℕ) : Prop :=
  ∀ f, Crosses J S.toList f → f ≠ b → ∃ x, (C x).spare = f

def CyclePair (C : X → Turn J) (D : Y → Turn J) (b : J.Edge) : Prop :=
  ∃ S T, Disjoint S T ∧ InducedRim J S ∧ InducedRim J T ∧
    Crosses J S.toList b ∧ Crosses J T.toList b ∧
    CoversSpares C b S ∧ CoversSpares D b T

lemma CoversSpares.mixed {M : J.Edge → Prop} {S : Finset ℕ}
    (hc : CoversSpares C b S) (hm : MixedBoundary S b M) : Mixed C M := by
  obtain ⟨⟨i,hi,hi',hmi⟩,⟨j,hj,hj',hmj⟩⟩ := hm
  obtain ⟨x,hx⟩ := hc i hi hi'
  obtain ⟨y,hy⟩ := hc j hj hj'
  exact ⟨⟨x,hx.symm ▸ hmi⟩,⟨y,hy.symm ▸ hmj⟩⟩

theorem CyclePair.matching (a : CyclePair C D b) (h : Primitive J) (hs : SimpleStars J) :
    ∃ M, IsPerfectMatching J M ∧ Mixed C M ∧ Mixed D M := by
  obtain ⟨S,T,hd,H,K,hb,hb',hC,hD⟩ := a
  have hj : ∃ z ∈ S, ∃ c ∈ T, Joins b z c := by
    simp only [Crosses,mem_toList] at hb hb'
    by_cases h₁ : (J.ends b).1 ∈ S
    · exact ⟨_,h₁,_,by_contra fun hn => disjoint_left.mp hd h₁ (hb'.mpr hn),Or.inl rfl⟩
    · have h₂ : (J.ends b).2 ∈ S := by tauto
      exact ⟨_,h₂,_,hb'.mpr (disjoint_left.mp hd h₂),Or.inr rfl⟩
  obtain ⟨z,hz,c,hc,hj⟩ := hj
  obtain ⟨M,hM,h₁,h₂⟩ := H.simultaneous K h hs hd hj hz hc
  exact ⟨M,hM,hC.mixed h₁,hD.mixed h₂⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {s r t : V} {φ : E → J.Edge} {A : Variations G t J φ X Y}

theorem saving_cycles (h : Primitive J) (hs : SimpleStars J) (a : CyclePair A.C A.D b) :
    Saving A := by
  obtain ⟨M,hM,hC,hD⟩ := a.matching h hs
  exact saving_of_matching A h hM hC hD

namespace Levels.Paths
variable {L : Levels G t E} (P : Paths L) (K : Turns L J φ)
include P

theorem two_terminal_cycles (h : Primitive J) (hs : SimpleStars J)
    (ha : TwoStars L φ s b) (hc : CyclePair K.C K.D b) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (saving_cycles (A := (P.expand K).variations K) h hs hc).two_terminal
    ((P.expand K).two_completion K ha)

theorem three_terminal_cycles (h : Primitive J) (hs : SimpleStars J)
    {spoke : Fin 3 → J.Edge} (ha : ThreeStars L φ s r spoke)
    (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) (hc : CyclePair K.C K.D (spoke 2)) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (saving_cycles (A := (P.expand K).variations K) h hs hc).three_terminal
    ((P.expand K).three_completion K ha) hsr hst hrt

end Levels.Paths
end Gap.Adaptive
