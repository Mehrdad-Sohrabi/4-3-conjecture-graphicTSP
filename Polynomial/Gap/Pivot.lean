import Gap.AccountsPrunedClass

/-! # Simultaneous changes of tail within contracted members -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

structure Redirect (X : Wiring M G) (A : X.Wire → V) : Prop where
  same : ∀ e, part M (A e) = part M (X.a e)
  fixed : ∀ e, part M (X.a e) = part M (X.b e) → A e = X.a e

namespace Redirect

variable (h : X.Redirect A)
include h

omit [DecidableEq V] in
lemma inner (e : Plan.Interior M) : A (.inl e) = X.a (.inl e) :=
  h.fixed _ (internal.mp e.property.1).2

omit [DecidableEq V] in
lemma loopless (e : X.Wire) : A e ≠ X.b e := by
  intro he
  have hf := h.fixed _ ((h.same e).symm.trans (congrArg (part M) he))
  exact (X.physical e).ne (hf.symm.trans he)

lemma solid : noBridge A X.b := by
  intro S e hi hj
  cases e with
  | inl e =>
    rw [h.inner] at hi
    change e.val.1 ∈ S at hi
    change e.val.2 ∉ S at hj
    obtain ⟨i,hi',j,hj',he,hne⟩ := core_bridgeless M S _ _ hi hj e.property.1
    obtain ⟨d,hd|hd⟩ := Plan.inner_edge he
    · refine ⟨.inl d,?_,?_⟩
      · intro h
        obtain rfl := Sum.inl.inj h
        exact hne.elim (fun h => h (congrArg Prod.fst hd.symm)) (fun h => h (congrArg Prod.snd hd.symm))
      rw [h.inner]
      simp [a,b,hd,hi',hj']
    refine ⟨.inl d,?_,?_⟩
    · intro h
      obtain rfl := Sum.inl.inj h
      simp [hd,hj'] at hi
    rw [h.inner]
    simp [a,b,hd,hi',hj']
  | inr e =>
    by_cases hc : ∃ i ∈ S, ∃ j ∉ S, (Contraction.core M).Adj i j
    · obtain ⟨i,hi',j,hj',he⟩ := hc
      obtain ⟨d,hd|hd⟩ := Plan.inner_edge he
      · exact ⟨.inl d,by simp,by rw [h.inner];simp [a,b,hd,hi',hj']⟩
      exact ⟨.inl d,by simp,by rw [h.inner];simp [a,b,hd,hi',hj']⟩
    push Not at hc
    have equal (i j) (h : (Contraction.core M).Adj i j) : i ∈ S ↔ j ∈ S :=
      ⟨fun hi => Classical.byContradiction fun hj => hc _ hi _ hj h,
        fun hj => Classical.byContradiction fun hi => hc _ hj _ hi h.symm⟩
    have hm (d : X.Wire) : A d ∈ S ↔ X.a d ∈ S := constant (p:=(· ∈ S)) equal (h.same d)
    obtain ⟨d,hd,hh⟩ := X.expanded S _ ((hm _).mp hi) hj
    exact ⟨d,hd,(hm _).trans hh⟩

lemma inner_eq (k : Member M) (v : V) : Missing.inner A X.b (fiber k) v = X.insideAt k v := by
  ext e
  have hm : A e ∈ fiber k ↔ X.a e ∈ fiber k := by rw [mem_fiber,h.same,mem_fiber]
  by_cases he : part M (X.a e) = part M (X.b e)
  · simp [Missing.inner,inc,h.fixed e he,insideAt]
  have hh : X.a e ∈ fiber k → X.b e ∉ fiber k :=
    fun ha hb => he ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)
  simp only [insideAt,Missing.inner,mem_filter,hm]
  tauto

end Redirect
end Gap.Ear.Wiring
