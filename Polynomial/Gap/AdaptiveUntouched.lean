import Gap.AdaptiveColour

/-!
# An untouched odd ring yields the strict two-site inequality

Every vertex on the ring is either a terminal or cubic after the
deletions. No extra assumptions on the arrangement of the arms or on
the position of two-edge cuts are needed.
-/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP Obstruction Peripheral Flexible Policy Labelled Terminal Source Source.Chains Slots Shore
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G H : SimpleGraph V}
    {p x : V} {r : ℕ → V} {n : ℕ}

lemma odd_closed {a : ℕ → Bool} (hc : a n = a 0) (he : ∀ i < n, a i ≠ a (i+1))
    (ho : Odd n) : False := by
  obtain ⟨k,rfl⟩ := ho
  have eq (j : ℕ) (hj : j ≤ k) : a (2*j) = a 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := he (2*j) (by omega)
      have h₂ := he (2*j+1) (by omega)
      have h₃ := ih (by omega)
      rw [Nat.mul_succ]
      cases h : a (2*j+1) <;> cases h' : a (2*j) <;>
        cases h'' : a (2*j+2) <;> grind
  exact he (2*k) (by omega) ((eq k le_rfl).trans hc.symm)

def Intact (G : SimpleGraph V) (p x : V) (r : ℕ → V) (n : ℕ) :=
  Odd n ∧ r n = r 0 ∧ ∀ i < n, Core G p x (r i) ∧ G.Adj (r i) (r (i+1))

namespace Intact
variable (P : Chains G (Core G p x) E)

lemma wire {i j : V} (hi : Core G p x i) (hj : Core G p x j) (he : G.Adj i j) :
    ∃ f : P.closed.graph.Edge,
      Joins f (Pack.key (⟨i,hi⟩ : Node (Core G p x))) (Pack.key (⟨j,hj⟩ : Node (Core G p x))) := by
  obtain ⟨e,he⟩ := P.all _ _ he
  refine ⟨P.wire (start G p x) (stop G p x) e,?_⟩
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl (by rw [P.wire_ends,P.from_node e ⟨_,hi⟩ ha,P.to_node e ⟨_,hj⟩ hb])
  exact Or.inr (by rw [P.wire_ends,P.from_node e ⟨_,hj⟩ ha,P.to_node e ⟨_,hi⟩ hb])

lemma impossible (h : Intact G p x r n) {f : ℕ → Bool} (hc : Coloured P.closed.graph f) : False := by
  obtain ⟨ho,hend,he⟩ := h
  have hm (i) (hi : i ≤ n) : Core G p x (r i) := by
    rcases hi.eq_or_lt with rfl|hi
    · rw [hend];exact (he 0 ho.pos).1
    exact (he i hi).1
  let a (i) := if hi : i ≤ n then f (Pack.key (⟨r i,hm i hi⟩ : Node (Core G p x))) else false
  refine odd_closed (a:=a) ?_ ?_ ho
  · rw [show a n = _ from dite_eq_left (le_refl n),show a 0 = _ from dite_eq_left (Nat.zero_le _)]
    exact congrArg f (congrArg Pack.key (Subtype.ext hend))
  intro i hi
  unfold a
  rw [dite_eq_left hi.le,dite_eq_left (show i+1 ≤ n from hi)]
  obtain ⟨g,hg⟩ := wire P (hm _ hi.le) (hm _ hi) (he i hi).2
  exact hc.adj hg

end Intact

theorem untouched (hc : ConnectedOn G univ 2) (hd : Subcubic G) (hne : p ≠ x)
    (h₁ : (neigh G p).card = 2) (h₂ : (neigh G x).card = 2) (h : Intact G p x r n) :
    ∃ a o, Tour G a ∧ OpenTour G p x o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨E,inst,⟨P⟩⟩ := build_chains (K:=Core G p x) hc hd hne h₁ (.inl rfl)
    (.inr (.inl rfl)) (fun _ he => Or.inr (Or.inr he))
  have hg := Protected.regular P hne h₁ h₂
  have hv := Protected.valid P hg hc
  apply (P.network (start G p x) (stop G p x)).of_policy hg
    (.inl (P.closing _ _)) (index_node (start G p x)) (index_node (stop G p x))
  by_contra hn
  obtain ⟨f,hf⟩ := Policy.colour hv hn
  exact h.impossible P hf

theorem untouched_after_deletion (hd : Subcubic G) (hne : p ≠ x)
    (hred : Reduced G H p x) (h : Intact H p x r n) :
    ∃ a o, Tour G a ∧ OpenTour G p x o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨hle,hc,h₁,h₂⟩ := hred
  obtain ⟨a,o,ha,ho,hs⟩ := untouched hc (Shore.down hd hle) hne h₁ h₂ h
  obtain ⟨ha',ho'⟩ := lift_states hle ha ho
  exact ⟨a,o,ha',ho',hs⟩

end Gap.Adaptive
