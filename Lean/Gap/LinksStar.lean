import Gap.LinksFamily

/-!
# Realizing a chosen virtual star

At most one label is used at each noncentral end. There is a single
exit, and each other participant leads to it in one or two directed
links. Substituting a tree oriented toward that exit preserves a strict
descending rank. A separate cut argument for bridge preservation is in
`Gap.LinksBridge`.
-/

namespace Gap.Links

open Finset
open scoped Classical
noncomputable section

variable {V E R Z I : Type} {L : Ends V E} {T : Tests V E R}

namespace Choice

variable (C : Choice T L)

/-- At noncentral participants there is just one attachment label. -/
theorem one_attachment (hn : T.prefixProperty) (ha : T.entrances)
    (e f : ↥C.chosen) (u v : V) (he : L.joins e.val u v) (hf : L.joins f.val u v) : e = f := by
  apply C.parallel hn ha
  have he' := C.joins e
  have hf' := C.joins f
  unfold Ends.joins at *
  grind

def star (S : Finset ↥C.chosen) (h : V) : Prop := ∀ e ∈ S, C.tail e = h ∨ C.head e = h

structure Exit (S : Finset ↥C.chosen) (h x : V) : Prop where
  chosen : x = h ∨ ∃ d ∈ S, C.tail d = h ∧ C.head d = x
  routes : ∀ e ∈ S, C.head e = x ∨
    ∃ d ∈ S, C.head e = h ∧ C.tail d = h ∧ C.head d = x
  earlier : ∀ e ∈ S, (C.containing x).card < (C.containing (C.tail e)).card
  participants : ∀ v, (∃ e ∈ S, C.tail e = v ∨ C.head e = v) →
    v = x ∨ ∃ e ∈ S, C.tail e = v

theorem star_exit (hn : T.prefixProperty) (ha : T.entrances)
    (S : Finset ↥C.chosen) (h : V) (hs : C.star S h) : ∃ x, C.Exit S h x := by
  obtain ⟨x,hx,hpath⟩ : ∃ x, (x = h ∨ ∃ d ∈ S, C.tail d = h ∧ C.head d = x) ∧
      ∀ e ∈ S, C.head e = x ∨ ∃ d ∈ S, C.head e = h ∧ C.tail d = h ∧ C.head d = x := by
    by_cases he : ∃ d ∈ S, C.tail d = h
    · obtain ⟨d,hd,hdh⟩ := he
      refine ⟨C.head d,.inr ⟨d,hd,hdh,rfl⟩,?_⟩
      intro e he'
      rcases hs e he' with h' | h'
      · exact .inl (congrArg C.head (C.unique_tail hn (h'.trans hdh.symm)))
      · exact .inr ⟨d,hd,h',hdh,rfl⟩
    · exact ⟨h,.inl rfl,fun e he' => .inl ((hs e he').resolve_left
        (fun h' => he ⟨e,he',h'⟩))⟩
  refine ⟨x,hx,hpath,?_,?_⟩
  · intro e he
    have h1 := C.link_drop ha e
    rcases hpath e he with h' | ⟨d,_,heh,hdh,hdx⟩
    · rwa [h'] at h1
    · have h2 := C.link_drop ha d
      rw [heh] at h1
      rw [hdh,hdx] at h2
      exact h2.trans h1
  · rintro v ⟨e,he,hv | hv⟩
    · exact .inr ⟨e,he,hv⟩
    rcases hpath e he with h' | ⟨d,hd,heh,hdh,_⟩
    · exact .inl (hv.symm.trans h')
    · exact .inr ⟨d,hd,hdh.trans (heh.symm.trans hv)⟩

theorem exit_earlier (f : V → ℕ) (hf : ∀ e, f (C.head e) < f (C.tail e))
    {S : Finset ↥C.chosen} {h x : V} (hx : C.Exit S h x) (e : ↥C.chosen) (he : e ∈ S) :
    f x < f (C.tail e) := by
  have h1 := hf e
  rcases hx.routes e he with h' | ⟨d,_,heh,hdh,hdx⟩
  · rwa [h'] at h1
  · have h2 := hf d
    rw [heh] at h1
    rw [hdh,hdx] at h2
    exact h2.trans h1

end Choice

namespace Expansion

variable [Fintype Z] (f : V → ℕ) (exit : I → V) (owner : Z → I) (depth : Z → ℕ)

/-- Keep all original vertices and insert each attaching tree just above
its exit in a gap in the original order. A one-vertex tree has depth zero. -/
def rank : V ⊕ Z → ℕ
  | .inl v => f v * ((∑ z, depth z) + 2)
  | .inr z => f (exit (owner z)) * ((∑ z, depth z) + 2) + depth z + 1

lemma original {v w : V} (h : f v < f w) :
    rank f exit owner depth (.inl v) < rank f exit owner depth (.inl w) :=
  Nat.mul_lt_mul_of_pos_right h (by omega)

lemma exit_decreases (z : Z) :
    rank f exit owner depth (.inl (exit (owner z))) < rank f exit owner depth (.inr z) := by
  simp only [rank]; omega

lemma inside {z w : Z} (he : owner z = owner w) (h : depth z < depth w) :
    rank f exit owner depth (.inr z) < rank f exit owner depth (.inr w) := by
  simp only [rank,he]; omega

lemma attachment {v : V} {z : Z} (h : f (exit (owner z)) < f v) :
    rank f exit owner depth (.inr z) < rank f exit owner depth (.inl v) := by
  have h1 := Nat.mul_le_mul_right ((∑ z, depth z) + 2) h
  rw [Nat.succ_mul] at h1
  have h2 : depth z ≤ ∑ w, depth w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  simp only [rank]
  omega

/-- Simultaneous rank extension for all replaced stars. -/
theorem ranks (C : Choice T L) (S : I → Finset ↥C.chosen) (hub : I → V)
    (hstar : ∀ i, C.Exit (S i) (hub i) (exit i))
    (hf : ∀ e, f (C.head e) < f (C.tail e)) :
    ∃ g : V ⊕ Z → ℕ, (∀ v w, f v < f w → g (.inl v) < g (.inl w)) ∧
      (∀ z, g (.inl (exit (owner z))) < g (.inr z)) ∧
      (∀ z w, owner z = owner w → depth z < depth w → g (.inr z) < g (.inr w)) ∧
      ∀ z e, e ∈ S (owner z) → g (.inr z) < g (.inl (C.tail e)) :=
  ⟨rank f exit owner depth,fun _ _ h => original _ _ _ _ h,
    exit_decreases _ _ _ _, fun _ _ h h' => inside _ _ _ _ h h',
    fun _ _ h => attachment _ _ _ _ (C.exit_earlier f hf (hstar _) _ h)⟩

end Expansion
end
end Gap.Links
