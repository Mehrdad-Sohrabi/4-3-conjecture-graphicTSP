import Gap.EarGuardSites

/-! # Site tests survive expansion of all virtual stars -/
noncomputable section
namespace Gap.Links
open Finset Expansion
open scoped Classical
variable {V E Z I K R F : Type}
  {owner : Z → I} {root : I → Z} {A : Z → Z → Prop}

namespace Choice
variable {B : Tree V} {L : Ends V E} {base : R → V} {kind : R → Kind K}
  {site : V → K} {atEnd : E → V → K}
  {d : V} {C : Choice (B.tests site (B.mark site L) base kind) L} {direct : ↥C.chosen → Prop}
  (S : C.Stars direct I) (D : Forest owner root A) (pin : C.Virtual direct → Z) (exit : I → V)

lemma Stars.guard (hcomp : ∀ u c, B.Duties site d u (.site c) →
    ∃ r, base r = u ∧ kind r = .site c) (hp : ∀ e, owner (pin e) = S.index e)
    (hx : ∀ i, C.Exit (S.part i) (S.hub i) (exit i)) :
    B.Guard site d Sum.inl
      (expand (coreTail B C direct) (D.source pin (C.fromVirtual direct)))
      (expand (coreHead B C direct) (D.target pin exit)) := by
  apply C.guard hcomp
  · intro k c hc u hu hne hp
    exact hc (.inl (.inl ⟨u,hu⟩)) (mt Sum.inl.inj hne) (mt Sum.inl.inj hp)
  intro k c hc e ht hh
  by_cases he : direct e
  · exact hc (.inl (.inr ⟨e,he⟩)) (mt Sum.inl.inj ht) (mt Sum.inl.inj hh)
  let f : C.Virtual direct := ⟨e,he⟩
  let u := C.fromVirtual direct
  have hQ (j) (h₁ : D.source pin u j ≠ .inl k) (h₂ : D.target pin exit j ≠ .inl k) :
      c (D.source pin u j) ↔ c (D.target pin exit j) := hc (.inr j) h₁ h₂
  have edge (g : C.Virtual direct) (hne : C.tail g.val ≠ k) :
      c (.inl (C.tail g.val)) ↔ c (.inr (D.fromPin pin g)) :=
    hQ (.inr g) (mt Sum.inl.inj hne) (by simp [Forest.target])
  have color (g : C.Virtual direct) (hne : C.tail g.val ≠ k) :
      c (.inl (C.tail g.val)) ↔ D.shade pin c (S.index g) := by
    have h := D.tint pin exit u k c hQ (D.fromPin pin g)
    rw [show owner (D.fromPin pin g).val = S.index g from hp g] at h
    exact (edge g hne).trans h
  rcases (hx _).routes _ (S.mem f) with he|⟨d,hd,hhead,htail,_⟩
  · have he' : exit (owner (D.fromPin pin f).val) = C.head e :=
      (congrArg exit (hp f)).trans he.symm
    have h := D.leave pin exit u k c hQ (D.fromPin pin f) (he'.symm ▸ hh)
    rw [he'] at h
    exact (edge f ht).trans h
  obtain ⟨hd',hidx⟩ := (mem_filter.mp hd).2
  let g : C.Virtual direct := ⟨d,hd'⟩
  have htail' : C.tail g.val = C.head e := htail.trans hhead.symm
  have h := color g (htail'.symm ▸ hh)
  rw [htail',show S.index g = S.index f from hidx] at h
  exact (color f ht).trans h.symm

end Choice
end Gap.Links
