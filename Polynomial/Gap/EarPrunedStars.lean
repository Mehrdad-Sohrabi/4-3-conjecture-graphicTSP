import Gap.EarPrunedBypass

/-! # Internal bypasses survive virtual-star expansion

If the deleted vertex is the exit of a star, different participating
tails can still communicate at the root of its attaching tree.
-/
noncomputable section
namespace Gap.Links
open Finset Expansion
open scoped Classical
variable {V E Z I K R F : Type}
  {owner : Z → I} {root : I → Z} {A : Z → Z → Prop}

namespace Expansion.Forest
variable (D : Forest owner root A) (pin : F → Z)

def shade (c : V ⊕ D.Vertex pin → Prop) (i : I) :=
  ∃ z : D.Vertex pin, z.val = root i ∧ c (.inr z)

lemma tint (exit : I → V) (u : F → V) (k : V) (c : V ⊕ D.Vertex pin → Prop)
    (hc : ∀ e, D.source pin u e ≠ .inl k → D.target pin exit e ≠ .inl k →
      (c (D.source pin u e) ↔ c (D.target pin exit e))) (z : D.Vertex pin) :
    c (.inr z) ↔ D.shade pin c (owner z.val) := by
  induction z using WellFounded.induction (measure fun z : D.Vertex pin => D.depth z.val).wf with
  | h z ih =>
    by_cases hz : z.val = root (owner z.val)
    · refine ⟨fun h => ⟨z,hz,h⟩,?_⟩
      rintro ⟨w,hw,hc⟩
      exact (show w = z from Subtype.ext (hw.trans hz.symm)) ▸ hc
    let w : D.Vertex pin := ⟨D.parent z.val,.above z.property hz⟩
    have he : D.target pin exit (.inl z) = .inr w := by
      simp only [target,Sum.elim_inl,dite_eq_right hz,w]
    have h := hc (.inl z) (by simp [source]) (by simp [he])
    rw [he] at h
    have hi := ih w (D.step _ hz).2
    have hh : owner w.val = owner z.val := D.same _
    rw [hh] at hi
    exact h.trans hi

lemma leave (exit : I → V) (u : F → V) (k : V) (c : V ⊕ D.Vertex pin → Prop)
    (hc : ∀ e, D.source pin u e ≠ .inl k → D.target pin exit e ≠ .inl k →
      (c (D.source pin u e) ↔ c (D.target pin exit e))) (z : D.Vertex pin)
    (hn : exit (owner z.val) ≠ k) : c (.inr z) ↔ c (.inl (exit (owner z.val))) := by
  induction z using WellFounded.induction (measure fun z : D.Vertex pin => D.depth z.val).wf with
  | h z ih =>
    rcases D.physical pin z exit with he|⟨w,he,hh,_,hl⟩
    · have h := hc (.inl z) (by simp [source]) (by simp [he,hn])
      rw [he] at h
      exact h
    have h := hc (.inl z) (by simp [source]) (by simp [he])
    rw [he] at h
    have hi := ih w hl (by rwa [hh])
    rw [hh] at hi
    exact h.trans hi

end Expansion.Forest

namespace Choice
variable {B : Tree V} {L : Ends V E} {base : R → V} {kind : R → Kind K}
  {site : V → K} {atEnd : E → V → K}
  {C : Choice (B.tests site atEnd base kind) L} {direct : ↥C.chosen → Prop}
  (S : C.Stars direct I) (D : Forest owner root A) (pin : C.Virtual direct → Z) (exit : I → V)

lemma Stars.bypass (hcomp : B.complete base kind) (hp : ∀ e, owner (pin e) = S.index e)
    (hx : ∀ i, C.Exit (S.part i) (S.hub i) (exit i)) :
    B.Bypass Sum.inl
      (expand (coreTail B C direct) (D.source pin (C.fromVirtual direct)))
      (expand (coreHead B C direct) (D.target pin exit)) := by
  apply C.bypass hcomp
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
