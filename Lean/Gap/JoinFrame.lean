import Gap.JoinProject

/-! # A common partial contraction with arbitrary registered stem requests -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly _root_.Gap.Collapse
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M}

structure Hybrid (X : Wiring M G) where
  T : Finset (Member M)
  A : X.Wire → V
  P : V → Finset X.Wire
  dir : X.Redirect A
  safe : Bundle P A X.b

namespace Hybrid
variable (H : Hybrid X)
abbrev Point (M : SimpleGraph V) := V × Bool ⊕ Member M

def fold (v : V × Bool) : Point M :=
  if part M v.1 ∈ H.T then .inr (part M v.1) else .inl v

def group : Point M → Member M := Sum.elim (fun v => part M v.1) id

abbrev a := Missing.tail H.P H.A
abbrev b := Missing.head H.P X.b
abbrev Edge := Retained H.a H.b H.fold

lemma group_fold (v : V × Bool) : group (H.fold v) = part M v.1 := by
  unfold fold
  split <;> rfl

lemma independent {v : V × Bool} (hv : part M v.1 ∉ H.T) (w : V × Bool) :
    H.fold w = H.fold v ↔ w = v := by
  unfold fold
  rw [ite_eq_right hv]
  split <;> grind

lemma difference (d : ↥X.labels) :
    (X.firstEnd d = group (H.fold (H.a (.inl (.inr d)))) ∧
     X.lastEnd d = group (H.fold (H.b (.inl (.inr d))))) ∨
    (X.lastEnd d = group (H.fold (H.a (.inl (.inr d)))) ∧
     X.firstEnd d = group (H.fold (H.b (.inl (.inr d))))) := by
  rw [H.group_fold,H.group_fold]
  change (X.firstEnd d = part M (H.A (.inr d)) ∧ X.lastEnd d = part M (X.stop d)) ∨
    (X.lastEnd d = part M (H.A (.inr d)) ∧ X.firstEnd d = part M (X.stop d))
  rw [H.dir.same]
  exact X.part_step d

def embed : ↥X.labels ↪ H.Edge where
  toFun d := ⟨.inl (.inr d),fun h => by
    have := H.difference d
    have hh : X.firstEnd d ≠ X.lastEnd d := Contraction.loopless d.val
    grind⟩
  inj' := by
    intro i j h
    exact Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val h))

def target : Missing.Label H.P → Member M
  | .inl (.inr d) => X.firstEnd d
  | e => group (H.fold (H.a e))

abbrev left (e : H.Edge) := H.fold (H.a e.val)
abbrev right (e : H.Edge) := H.fold (H.b e.val)
def l (e : H.Edge) := if group (H.left e) = H.target e.val then H.left e else H.right e
def r (e : H.Edge) := if group (H.left e) = H.target e.val then H.right e else H.left e

lemma orient : Oriented H.a H.b H.fold H.l H.r := by
  intro e
  unfold l r
  split
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

lemma matchEnds (d : ↥X.labels) :
    group (H.l (H.embed d)) = X.firstEnd d ∧ group (H.r (H.embed d)) = X.lastEnd d := by
  have hh : X.firstEnd d ≠ X.lastEnd d := Contraction.loopless d.val
  have h : (X.firstEnd d = group (H.left (H.embed d)) ∧ X.lastEnd d = group (H.right (H.embed d))) ∨
      (X.lastEnd d = group (H.left (H.embed d)) ∧ X.firstEnd d = group (H.right (H.embed d))) :=
    H.difference d
  have ht : H.target (H.embed d).val = X.firstEnd d := rfl
  unfold l r
  rw [ht]
  split <;> grind

lemma endpoints (e : H.Edge) (hk : k ∈ H.T) :
    (H.l e = .inr k ↔ group (H.l e) = k) ∧ (H.r e = .inr k ↔ group (H.r e) = k) := by
  have h (v : V × Bool) : H.fold v = .inr k ↔ group (H.fold v) = k := by
    rw [H.group_fold]
    unfold fold
    split <;> simp
    grind
  unfold l r
  split <;> exact ⟨h _,h _⟩

lemma external (e : H.Edge) (hk : k ∈ H.T)
    (hx : H.l e = .inr k ∨ H.r e = .inr k) : ∃ d, H.embed d = e := by
  have ne : group (H.left e) ≠ group (H.right e) := by
    have h₀ := H.endpoints e hk
    have h₁ := H.orient.loopless e
    have hn : group (H.l e) ≠ group (H.r e) := by grind
    unfold l r at hn
    split at hn <;> grind
  unfold left right at ne
  rw [H.group_fold,H.group_fold] at ne
  rcases e with ⟨(i|s),he⟩
  · change part M (H.A i) ≠ part M (X.b i) at ne
    rw [H.dir.same] at ne
    rcases i with e|d
    · exact (ne (internal.mp e.property.1).2).elim
    exact ⟨d,Subtype.ext rfl⟩
  exact (ne rfl).elim

end Hybrid
end Gap.Ear.Wiring

