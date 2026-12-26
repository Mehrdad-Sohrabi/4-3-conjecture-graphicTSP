import Gap.EarLayerTour

/-! # Strong site tests

For a given child site require a link to another branch or to the
parent side, disallowing a return to the tested member. These tests
can use the usual link orientation theorem. A link into an ancestor
is marked there by the site of the branch it came from.
-/
noncomputable section
namespace Gap.Links
open Finset
open scoped Classical
variable {V E W I J R K : Type} {B : Tree V} {L : Ends V E} {G : SimpleGraph W}
  {s : V → K} {u x y v : V} {c : K}

def Tree.Site (B : Tree V) (s : V → K) (u : V) (c : K) (x : V) :=
  x ≠ u ∧ B.parent x = u ∧ s x = c

lemma Tree.Site.apart (h : B.Site s u c x) : x ≠ B.root := by
  intro he
  have hp := h.2.1
  rw [he,B.fixed] at hp
  exact h.1 (he.trans hp)

lemma Tree.Site.below (h : B.Site s u c x) : B.Below u x :=
  h.2.1 ▸ B.parent_step x

lemma Tree.Site.mem (h : B.Site s u c x) : x ∈ B.shore s u (.site c) :=
  ⟨x,h.1,h.2.1,h.2.2,B.refl _⟩

lemma Tree.below_site (h : x ∈ B.shore s u (.site c)) : x ≠ u := by
  obtain ⟨z,hz,hp,hs,h⟩ := h
  intro he
  subst x
  exact hz (h.antisymm (hp ▸ B.parent_step z))

def Tree.Window (B : Tree V) (s : V → K) (u : V) (c : K) :=
  (∃ x, B.Site s u c x) ∧ ∃ y, y ≠ u ∧ y ∉ B.shore s u (.site c)

def Tree.mark (B : Tree V) (s : V → K) (L : Ends V E) (e : E) (u : V) : K :=
  if h : ∃ c, ∃ x, L.joins e x u ∧ x ∈ B.shore s u (.site c) then h.choose else s u

lemma Tree.marked {e : E} (hj : L.joins e x u) (hs : x ∈ B.shore s u (.site c)) :
    B.mark s L e u = c := by
  have h : ∃ c, ∃ x, L.joins e x u ∧ x ∈ B.shore s u (.site c) := ⟨c,x,hj,hs⟩
  rw [mark,dite_eq_left h]
  obtain ⟨z,hz,hh⟩ := h.choose_spec
  have he : x = z := by unfold Ends.joins at hj hz;grind
  subst z
  obtain ⟨i,hi,hpi,hsi,hi'⟩ := hh
  obtain ⟨j,hj,hpj,hsj,hj'⟩ := hs
  exact hsi.symm.trans ((congrArg s (same_child hi hpi hj hpj hi' hj')).trans hsj)

def Tree.Duties (B : Tree V) (s : V → K) (d : V) (u : V) : Kind K → Prop
  | .leaf => u ≠ B.root ∧ ¬B.hasChild u
  | .internal => u ≠ B.root ∧ B.hasChild u
  | .site c => B.Window s u c ∧ d ∉ B.shore s u (.site c)

def Tree.Guard (B : Tree V) (s : V → K) (d : V) (p : V → W) (a b : J → W) :=
  ∀ u c, B.Duties s d u (.site c) →
  ∃ w, B.Site s u c w ∧ ∃ z, ((u ≠ B.root ∧ z = B.parent u) ∨
    (z ≠ u ∧ B.parent z = u ∧ s z ≠ c)) ∧
      ∀ Q : W → Prop, (∀ e, a e ≠ p u → b e ≠ p u → (Q (a e) ↔ Q (b e))) →
        (Q (p w) ↔ Q (p z))

lemma Tree.Guard.map {p : V → W} {a b : J → W} {d : V} (h : B.Guard s d p a b)
    (f : W → I) (hf : Function.Injective f) :
    B.Guard s d (f ∘ p) (f ∘ a) (f ∘ b) := by
  intro u c hc
  obtain ⟨w,hw,z,hz,he⟩ := h _ _ hc
  exact ⟨w,hw,z,hz,fun Q h => he (Q ∘ f) (fun e ha hb => h e (hf.ne ha) (hf.ne hb))⟩

end Gap.Links
