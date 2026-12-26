import Gap.Common

/-!
# Private requirements and the orientation of covering links

Section 13. A requirement has a lower shore and a test on the label
and exterior endpoint. This permits an exceptional upper endpoint
where only some attachment sites are allowed. Links are undirected
and labelled, so parallel links are permitted.
-/

namespace Gap.Links

open Finset
open scoped Classical
noncomputable section

variable {V E R : Type}

structure Ends (V E : Type) where
  a : E → V
  b : E → V

def Ends.joins (L : Ends V E) (e : E) (u v : V) : Prop :=
  (L.a e = u ∧ L.b e = v) ∨ (L.a e = v ∧ L.b e = u)

structure Tests (V E R : Type) where
  lower : R → Set V
  allow : R → E → V → Prop

variable {L : Ends V E} {T : Tests V E R}

def Tests.out (T : Tests V E R) (r : R) (e : E) (v : V) : Prop :=
  v ∉ T.lower r ∧ T.allow r e v

def Tests.covers (T : Tests V E R) (L : Ends V E) (r : R) (e : E) : Prop :=
  ∃ u v, L.joins e u v ∧ u ∈ T.lower r ∧ T.out r e v

def Tests.meets (T : Tests V E R) (L : Ends V E) (S : Finset E) : Prop :=
  ∀ r, ∃ e ∈ S, T.covers L r e

/-- At a common possible tail, one test implies the other. This is the
initial segment condition of Section 13. -/
def Tests.prefixProperty (T : Tests V E R) : Prop :=
  ∀ r s u, u ∈ T.lower r → u ∈ T.lower s →
    (∀ e v, T.out r e v → T.out s e v) ∨
    (∀ e v, T.out s e v → T.out r e v)

/-- A possible link entrance from a disallowed upper endpoint cannot
be oriented toward the descendant by any lower-shore test. -/
def Tests.entrances (T : Tests V E R) : Prop :=
  ∀ r s e u v, u ∈ T.lower s → T.out s e v → u ∉ T.lower r → v ∈ T.lower r →
    T.allow r e u

/-- A selected family of links, each oriented according to a test it alone
covers. Subtypes permit empty families and empty requirement types. -/
structure Choice (T : Tests V E R) (L : Ends V E) where
  chosen : Finset E
  meets : T.meets L chosen
  minimal : ∀ S, S ⊆ chosen → T.meets L S → S = chosen
  test : ↥chosen → R
  tail : ↥chosen → V
  head : ↥chosen → V
  joins : ∀ e, L.joins e.val (tail e) (head e)
  inside : ∀ e, tail e ∈ T.lower (test e)
  outside : ∀ e, T.out (test e) e.val (head e)
  exclusive : ∀ e f : ↥chosen, T.covers L (test e) f.val → f = e

theorem select [Fintype E] (hall : ∀ r, ∃ e, T.covers L r e) :
    Nonempty (Choice T L) := by
  let candidates : Finset (Finset E) := univ.filter (T.meets L)
  have hc : candidates.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro r
    obtain ⟨e,he⟩ := hall r
    exact ⟨e,mem_univ _,he⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image candidates Finset.card hc
  have hs : T.meets L S := (mem_filter.mp hS).2
  have hminimal (W : Finset E) (hw : W ⊆ S) (hm : T.meets L W) : W = S :=
    eq_of_subset_of_card_le hw (hmin W (mem_filter.mpr ⟨mem_univ _,hm⟩))
  have hpriv (e : ↥S) : ∃ r, T.covers L r e.val ∧ ∀ f : ↥S, T.covers L r f.val → f = e := by
    have hn : ¬ T.meets L (S.erase e.val) := by
      intro hm
      have he := hminimal _ (erase_subset _ _) hm
      exact notMem_erase e.val S (he.symm ▸ e.property)
    unfold Tests.meets at hn
    push Not at hn
    obtain ⟨r,hr⟩ := hn
    have huniq (f : ↥S) (hf : T.covers L r f.val) : f = e := by
      by_contra h
      exact hr f.val (mem_erase.mpr ⟨fun he => h (Subtype.ext he), f.property⟩) hf
    obtain ⟨f,hf,hfc⟩ := hs r
    have he : f = e.val := congrArg Subtype.val (huniq ⟨f,hf⟩ hfc)
    exact ⟨r,he ▸ hfc,huniq⟩
  choose test hcov huniq using hpriv
  unfold Tests.covers at hcov
  choose tail head hj hi ho using hcov
  exact ⟨⟨S,hs,hminimal,test,tail,head,hj,hi,ho,huniq⟩⟩

namespace Choice

variable (C : Choice T L)

theorem unique_tail (hn : T.prefixProperty) : Function.Injective C.tail := by
  intro e f he
  have h1 := C.inside e
  have h2 : C.tail e ∈ T.lower (C.test f) := he.symm ▸ C.inside f
  rcases hn _ _ _ h1 h2 with h | h
  · exact C.exclusive f e ⟨_,_,C.joins e,h2,h _ _ (C.outside e)⟩
  · exact (C.exclusive e f ⟨_,_,C.joins f,he ▸ h1,h _ _ (C.outside f)⟩).symm

theorem no_entry (ha : T.entrances) (e f : ↥C.chosen) (h : C.head f ∈ T.lower (C.test e)) :
    C.tail f ∈ T.lower (C.test e) := by
  by_contra hn
  have hallow := ha _ _ _ _ _ (C.inside f) (C.outside f) hn h
  have he := C.exclusive e f ⟨_,_,(C.joins f).symm,h,hn,hallow⟩
  subst f
  exact (C.outside e).1 h

/-- The number of selected private shores containing a vertex drops
strictly along a selected link and weakly along each parent arc. -/
def containing (v : V) : Finset ↥C.chosen :=
  univ.filter fun e => v ∈ T.lower (C.test e)

@[simp] theorem mem_containing {e : ↥C.chosen} {v : V} :
    e ∈ C.containing v ↔ v ∈ T.lower (C.test e) := by simp [containing]

theorem link_drop (ha : T.entrances) (e : ↥C.chosen) :
    (C.containing (C.head e)).card < (C.containing (C.tail e)).card := by
  apply card_lt_card
  refine ⟨fun f hf => (C.mem_containing).mpr (C.no_entry ha f e ((C.mem_containing).mp hf)), ?_⟩
  intro h
  exact (C.outside e).1 ((C.mem_containing).mp (h ((C.mem_containing).mpr (C.inside e))))

def rank [Fintype V] (depth : V → ℕ) (v : V) :=
  (C.containing v).card * ((∑ i, depth i) + 1) + depth v

theorem link_decreases [Fintype V] (ha : T.entrances) (depth : V → ℕ) (e : ↥C.chosen) :
    C.rank depth (C.head e) < C.rank depth (C.tail e) := by
  have hlt := Nat.mul_le_mul_right ((∑ i, depth i) + 1) (C.link_drop ha e)
  have hbound : depth (C.head e) ≤ ∑ i, depth i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  rw [Nat.succ_mul] at hlt
  unfold rank
  omega

theorem parent_decreases [Fintype V] (depth : V → ℕ) {u v : V} (hd : depth v < depth u)
    (hl : ∀ r, v ∈ T.lower r → u ∈ T.lower r) : C.rank depth v < C.rank depth u := by
  have hsub : C.containing v ⊆ C.containing u :=
    fun e he => C.mem_containing.mpr (hl _ (C.mem_containing.mp he))
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card hsub)) hd

/-- Parallel selected labels cannot occur in a virtual star, even with
opposite orientations. -/
theorem parallel (hn : T.prefixProperty) (ha : T.entrances) (e f : ↥C.chosen)
    (h : C.tail e = C.tail f ∧ C.head e = C.head f ∨
         C.tail e = C.head f ∧ C.head e = C.tail f) : e = f := by
  rcases h with h | h
  · exact C.unique_tail hn h.1
  · have h1 := C.link_drop ha e
    rw [h.1,h.2] at h1
    exact (h1.not_ge (C.link_drop ha f).le).elim

theorem covers_test (r : R) : ∃ e : ↥C.chosen,
    (C.tail e ∈ T.lower r ∧ T.out r e.val (C.head e)) ∨
    (C.head e ∈ T.lower r ∧ T.out r e.val (C.tail e)) := by
  obtain ⟨e,he,u,v,hj,hi,ho⟩ := C.meets r
  let f : ↥C.chosen := ⟨e,he⟩
  have hj' := C.joins f
  change L.joins f.val u v at hj
  have h : (C.tail f = u ∧ C.head f = v) ∨ (C.tail f = v ∧ C.head f = u) := by
    unfold Ends.joins at *
    grind
  refine ⟨f,?_⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨hi,ho⟩
  · exact .inr ⟨hi,ho⟩

end Choice

theorem orient [Fintype E] [Fintype V] (hall : ∀ r, ∃ e, T.covers L r e)
    (hn : T.prefixProperty) (ha : T.entrances)
    (parent : V → V → Prop) (depth : V → ℕ)
    (hd : ∀ u v, parent u v → depth v < depth u)
    (hl : ∀ u v, parent u v → ∀ r, v ∈ T.lower r → u ∈ T.lower r) :
    ∃ (C : Choice T L) (f : V → ℕ), Function.Injective C.tail ∧
      (∀ u v, parent u v → f v < f u) ∧ (∀ e, f (C.head e) < f (C.tail e)) ∧
      (∀ e d, C.head d ∈ T.lower (C.test e) → C.tail d ∈ T.lower (C.test e)) := by
  obtain ⟨C⟩ := select hall
  exact ⟨C,C.rank depth,C.unique_tail hn,
    fun u v h => C.parent_decreases depth (hd u v h) (hl u v h),
    C.link_decreases ha depth,C.no_entry ha⟩

end
end Gap.Links
