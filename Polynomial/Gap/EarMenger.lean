import Gap.EarPaths

/-!
# The common-blocker criterion

No restrictions on the number of possible starts, and a target may
itself be a start. Unreachable starts can be discarded when testing
for two disjoint routes. Transitivity needs reachability of the middle
start, just as in the first-ear argument.
-/
noncomputable section
namespace Gap.Ear
open Finset
open scoped Classical
variable {V I : Type} {G : SimpleGraph V} {s t x y z : V} {u : I → V}

lemma Pair.ne (h : Pair G s t x y) : x ≠ y := by
  obtain ⟨l,m,p,q,_,_,hd⟩ := h
  rintro rfl
  exact hd p.first q.first

lemma Pair.free (h : Pair G s t x y) : ¬ Together G s t x y := by
  obtain ⟨l,m,p,q,_,_,hd⟩ := h
  rintro ⟨r,hx,hy⟩
  exact hd (hx _ _ p (.inl rfl)) (hy _ _ q (.inr rfl))

lemma Pair.swap (h : Pair G s t x y) : Pair G t s y x := by
  obtain ⟨l,m,p,q,hn,hk,hd⟩ := h
  exact ⟨m,l,q,p,hk,hn,hd.symm⟩

lemma Together.symm (h : Together G s t x y) : Together G s t y x := by
  obtain ⟨r,hx,hy⟩ := h
  exact ⟨r,hy,hx⟩

lemma Together.refl (G : SimpleGraph V) (s t x : V) : Together G s t x x :=
  ⟨x,fun _ _ h _ => h.first,fun _ _ h _ => h.first⟩

lemma reaches_of_free (h : ¬ Together G s t x y) : ToEither G s t x := by
  by_contra hn
  exact h ⟨y,fun z l p hz => (hn ⟨z,l,p,hz⟩).elim,fun _ _ p _ => p.first⟩

variable [Fintype V]

/-- Menger's theorem for two fixed targets and an arbitrary collection
of starts. The one-vertex separator is allowed to be an endpoint. -/
theorem menger (hst : s ≠ t) :
    Unblocked G u s t ↔ ∃ i j, Pair G s t (u i) (u j) := by
  constructor
  · intro hb
    let J := {i // ToEither G s t (u i)}
    let v : J → V := fun i => u i.val
    have hb' : Unblocked G v s t := by
      intro r
      obtain ⟨i,hi⟩ := hb r
      have hh : ToEither G s t (u i) := by
        by_contra hn
        exact hi (fun y l p hy => (hn ⟨y,l,p,hy⟩).elim)
      exact ⟨⟨i,hh⟩,hi⟩
    obtain ⟨p,⟨i,hi⟩,⟨j,hj⟩,h⟩ := routable_cut hst (fun i => i.property) hb'
    exact ⟨i.val,j.val,h i j hi hj⟩
  · rintro ⟨i,j,h⟩ r
    by_cases hi : Blocks G s t r (u i)
    · exact ⟨j,fun hj => h.free ⟨r,hi,hj⟩⟩
    exact ⟨i,hi⟩

theorem blocked_iff (hst : s ≠ t) : Together G s t x y ↔
    ¬Pair G s t x y ∧ ¬Pair G s t y x := by
  constructor
  · exact fun h => ⟨fun p => p.free h,fun p => p.free h.symm⟩
  rintro ⟨h1,h2⟩
  by_contra hn
  let v : Bool → V := fun b => if b then x else y
  have hb : Unblocked G v s t := by
    intro r
    by_cases hx : Blocks G s t r x
    · exact ⟨false,fun hy => hn ⟨r,hx,hy⟩⟩
    exact ⟨true,hx⟩
  obtain ⟨i,j,p⟩ := (menger hst).mp hb
  cases i <;> cases j
  · exact p.ne rfl
  · exact h2 p
  · exact h1 p
  · exact p.ne rfl

/-- Common blocking is transitive on the starts that can reach a target.
The proof uses the universal routable cut with just three starting labels. -/
lemma Together.trans (h : Together G s t x y) (g : Together G s t y z)
    (hy : ToEither G s t y) : Together G s t x z := by
  by_cases hst : s = t
  · subst t
    have every (a) : Blocks G s s s a := by
      intro b l p hb
      rw [← hb.elim id id]
      exact p.last
    exact ⟨s,every _,every _⟩
  by_contra hn
  let v : Option Bool → V
    | none => y
    | some true => x
    | some false => z
  have reaches : ∀ i, ToEither G s t (v i) := by
    rintro (_|(_|_))
    · exact hy
    · exact reaches_of_free (fun h => hn h.symm)
    · exact reaches_of_free hn
  have hb : Unblocked G v s t := by
    intro r
    by_cases hx : Blocks G s t r x
    · exact ⟨some false,fun hz => hn ⟨r,hx,hz⟩⟩
    exact ⟨some true,hx⟩
  obtain ⟨p,⟨a,ha⟩,⟨b,hb⟩,hp⟩ := routable_cut hst reaches hb
  have same (i) : p i ↔ p none := by
    have blocked : Together G s t (v i) (v none) := by
      rcases i with _|(_|_)
      · exact Together.refl _ _ _ _
      · exact g.symm
      · exact h
    exact ⟨fun hi => by_contra fun hy => (hp i none hi hy).free blocked,
      fun hy => by_contra fun hi => (hp none i hy hi).free blocked.symm⟩
  exact hb ((same b).mpr ((same a).mp ha))

end Gap.Ear
