import Poly.OuterValid
import Poly.ParityCriterion
import Gap.EarPhysical

/-! # Local rules that preserve physical edge parity

A doubled connection may be inserted freely. Multiple labels with the
same two endpoints are counted separately, in either orientation. Only
the tail's cell pays for each label.
-/

namespace Poly.Outer.Direct
open GraphicTSP Finset Gap Gap.Ear Gap.Contraction Gap.Accounts Gap.Missing Gap.Assembly
open scoped Classical

section Rule
variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F]

def charged (a b : F → V) (S : Finset V) (C : F → Bool) (i j : V) :=
  (univ.filter fun e => a e ∈ S ∧ C e = true ∧
    ((a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i))).card

def Reflects (a b : F → V) (S : Finset V) (C : F → Bool) (m : Piece V) : Prop :=
  ∀ i j, Even (m i j + charged a b S C i j)

/-- The universal local rule for the prescribed bundle table. -/
def Rule (G : SimpleGraph V) (a b : F → V) (S R : Finset V) (rank : V → ℕ)
    (c : ℝ) (P : V → Finset F) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → ℝ) (B : I → F → Bool),
    SiteLaw a b S p B → Equipped P S p B → ∃ M : I → Piece V,
      (∀ i, Local G a b S R rank (B i) (M i)) ∧
      (∀ i, Reflects a b S (B i) (M i)) ∧
      ∑ i, p i * (3 * length (M i)) ≤ c

variable {G : SimpleGraph V} {a b : F → V} {S R : Finset V}
  {rank : V → ℕ} {c : ℝ} {P : V → Finset F}

theorem Rule.mono {d : ℝ} (h : Rule G a b S R rank c P) (hle : c ≤ d) :
    Rule G a b S R rank d P := by
  intro I inst p B hw he
  obtain ⟨M,hm,hr,hp⟩ := h p B hw he
  exact ⟨M,hm,hr,hp.trans hle⟩

theorem Rule.gate [DecidableEq F] (h : Rule G a b S R rank c P) (hb : Bundle P a b) :
    GateCan G a b S R rank c := by
  refine ⟨P,hb,?_⟩
  intro I inst p B hw he
  obtain ⟨M,hm,_,hp⟩ := h p B hw he
  exact ⟨M,hm,hp⟩

end Rule

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A certificate concerns only a particular cover and a proposed input
for the joint-law program. No output multiplicity matrix is supplied. -/
def Certificate (C : Cover G) (z : Outer.Input) : Prop :=
  ∃ (X : Wiring C.packing G) (d : Encoding X.a X.b z.1) (P : Fin n → Finset X.Wire)
    (v : Fin n) (roots : C.Piece → Finset (Fin n)) (price : C.Piece → ℝ),
    (∀ i, d.name i = i.val) ∧ Requests d z.2 P ∧ Bundle P X.a X.b ∧
    (∀ k, roots k ⊆ {v}) ∧
    (∀ k, Rule G X.a X.b (fiber k) (roots k) X.level (price k) P) ∧
    ∑ k, price k ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect

end Poly.Outer.Direct
