import Gap.LinksCombined

/-!
# The attaching trees for virtual stars

In each used off-tree component take the inner end of its exit
attachment as the local root. A finite breadth-first forest reaches
every vertex. Prune it down to the paths from the inner ends of the
other attachments. Every retained vertex has an incoming edge and
one outgoing edge. Each star contributes one exit edge. The resulting
labelled arcs satisfy the hypotheses of the expansion cut argument.
-/

namespace Gap.Links.Expansion

open Finset
open scoped Classical
noncomputable section

variable {V Z I F : Type} {owner : Z → I} {root : I → Z} {A : Z → Z → Prop}

/-- Connectivity restricted to each off-tree component. -/
def ConnectedParts (owner : Z → I) (A : Z → Z → Prop) :=
  ∀ i (P : Z → Prop), (∀ a b, owner a = i → owner b = i → A a b → (P a ↔ P b)) →
    ∀ u v, owner u = i → owner v = i → (P u ↔ P v)

structure Forest (owner : Z → I) (root : I → Z) (A : Z → Z → Prop) where
  parent : Z → Z
  depth : Z → ℕ
  same : ∀ z, owner (parent z) = owner z
  step : ∀ z, z ≠ root (owner z) → A z (parent z) ∧ depth (parent z) < depth z

private inductive Reach (owner : Z → I) (root : I → Z) (A : Z → Z → Prop) : Z → ℕ → Prop
  | start (i : I) : Reach owner root A (root i) 0
  | step {a b : Z} {n : ℕ} : owner a = owner b → A a b →
      Reach owner root A b n → Reach owner root A a (n+1)

theorem forest_exists (hconn : ConnectedParts owner A) (hr : ∀ i, owner (root i) = i)
    (hs : ∀ z w, A z w → A w z) : Nonempty (Forest owner root A) := by
  have hex (z : Z) : ∃ n, Reach owner root A z n := by
    let P := fun a => ∃ n, Reach owner root A a n
    have he (a b : Z) (ha : owner a = owner z) (hb : owner b = owner z) (hab : A a b) :
        P a ↔ P b := by
      constructor
      · rintro ⟨n,h⟩; exact ⟨_,.step (hb.trans ha.symm) (hs _ _ hab) h⟩
      · rintro ⟨n,h⟩; exact ⟨_,.step (ha.trans hb.symm) hab h⟩
    exact (hconn (owner z) P he z _ rfl (hr (owner z))).mpr ⟨0,.start _⟩
  let depth := fun z => Nat.find (hex z)
  have hp (z : Z) : ∃ w, owner w = owner z ∧
      (z ≠ root (owner z) → A z w ∧ depth w < depth z) := by
    have hmin : Reach owner root A z (depth z) := Nat.find_spec (hex z)
    generalize h : depth z = n at hmin ⊢
    cases hmin with
    | start i => exact ⟨_,rfl,fun hn => (hn (by rw [hr])).elim⟩
    | @step a b m hown ha hb => exact ⟨b,hown.symm,fun _ => ⟨ha,
        Nat.lt_succ_of_le (Nat.find_min' (hex b) hb)⟩⟩
  choose p ho hd using hp
  exact ⟨⟨p,depth,ho,hd⟩⟩

namespace Forest
variable (D : Forest owner root A) (pin : F → Z)

/-- Only vertices lying on a participant's path to its exit are kept. -/
inductive Used : Z → Prop
  | pin (f : F) : Used (pin f)
  | above {z : Z} : Used z → z ≠ root (owner z) → Used (D.parent z)

abbrev Vertex := {z : Z // D.Used pin z}
abbrev Label := D.Vertex pin ⊕ F

def fromPin (f : F) : D.Vertex pin := ⟨pin f,.pin f⟩

def source (u : F → V) : D.Label pin → V ⊕ D.Vertex pin :=
  Sum.elim Sum.inr (fun f => Sum.inl (u f))

def target (exit : I → V) : D.Label pin → V ⊕ D.Vertex pin :=
  Sum.elim (fun z => if h : z.val = root (owner z.val) then Sum.inl (exit (owner z.val))
    else Sum.inr ⟨D.parent z.val,.above z.property h⟩) (fun f => .inr (D.fromPin pin f))

lemma used_case (z : D.Vertex pin) :
    (∃ f, pin f = z.val) ∨
      ∃ w : D.Vertex pin, w.val ≠ root (owner w.val) ∧ D.parent w.val = z.val := by
  rcases z with ⟨z,hz⟩
  cases hz with
  | pin f => exact .inl ⟨f,rfl⟩
  | @above w h hn => exact .inr ⟨⟨w,h⟩,hn,rfl⟩

lemma physical (z : D.Vertex pin) (exit : I → V) :
    D.target pin exit (.inl z) = .inl (exit (owner z.val)) ∨
      ∃ w, D.target pin exit (.inl z) = .inr w ∧ owner w.val = owner z.val ∧
        A z.val w.val ∧ D.depth w.val < D.depth z.val := by
  by_cases h : z.val = root (owner z.val)
  · left; simp only [target,Sum.elim_inl,dite_eq_left h]
  · right
    exact ⟨⟨D.parent z.val,.above z.property h⟩,by simp only [target,Sum.elim_inl,dite_eq_right h],
      D.same _,D.step _ h⟩

lemma attached (u v : F → V) (exit : I → V) (star : F → I)
    (hp : ∀ f, owner (pin f) = star f)
    (hh : ∀ f, v f = exit (star f) ∨ ∃ g, star g = star f ∧ u g = v f) :
    Attached u v (D.source pin u) (D.target pin exit) exit
      (fun z : D.Vertex pin => owner z.val) star (fun z => D.depth z.val) := by
  constructor
  · intro z
    refine ⟨.inl z,rfl,?_⟩
    rcases D.physical pin z exit with h | ⟨w,hw,he,_,hd⟩
    · exact .inl h
    · exact .inr ⟨w,hw,he,hd⟩
  · intro z
    rcases D.used_case pin z with ⟨f,hf⟩ | ⟨w,hw,he⟩
    · refine ⟨.inr f,?_,.inl ⟨u f,rfl⟩⟩
      exact congrArg Sum.inr (show D.fromPin pin f = z from Subtype.ext hf)
    · refine ⟨.inl w,?_,.inr ⟨w,rfl,?_⟩⟩
      · simp only [target,Sum.elim_inl,dite_eq_right hw]
        exact congrArg Sum.inr (Subtype.ext he)
      · exact he ▸ (D.step w.val hw).2
  · exact fun f => ⟨D.fromPin pin f,hp f,.inr f,rfl,rfl⟩
  · exact hh

/-- The rank used for an attaching tree also handles its final edge to
the exit and each of its attachment edges from original vertices. -/
lemma descending [Fintype Z] (u : F → V) (exit : I → V) (f : V → ℕ)
    (h : ∀ e, f (exit (owner (pin e))) < f (u e)) :
    ∃ g : V ⊕ D.Vertex pin → ℕ, (∀ i j, f i < f j → g (.inl i) < g (.inl j)) ∧
      ∀ e, g (D.target pin exit e) < g (D.source pin u e) := by
  let own := fun z : D.Vertex pin => owner z.val
  let dep := fun z : D.Vertex pin => D.depth z.val
  refine ⟨rank f exit own dep,fun _ _ h => original _ _ _ _ h,?_⟩
  rintro (z|e)
  · rcases D.physical pin z exit with he | ⟨w,he,hw,_,hd⟩
    · rw [he]; exact exit_decreases f exit own dep z
    · rw [he]; exact inside f exit own dep (w := z) (z := w) hw hd
  · exact attachment f exit own dep (z := D.fromPin pin e) (h e)

end Forest

end
end Gap.Links.Expansion
