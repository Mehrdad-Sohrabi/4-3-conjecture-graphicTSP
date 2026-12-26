import Gap.SourceGrouped

/-! # Transfer exterior paths through a simultaneous split -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Circle.Stem
open scoped Classical
variable {X D Y F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {a b : D → X} {x : X} {l r : F → Y} {y : Y} {j : D ↪ F} {T : Finset D}

omit [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F] [Fintype Y] [DecidableEq Y] [DecidableEq X] in
lemma Station.colour (h : Station a b x l r y j) (S : Finset Y)
    (hs : ∀ f, l f ≠ y → r f ≠ y → (l f ∈ S ↔ r f ∈ S)) :
    ∃ U : Finset X, (∀ e, a e ≠ x → b e ≠ x → (a e ∈ U ↔ b e ∈ U)) ∧
      ∀ e i v, Touch a b x e i → Touch l r y (j e) v → (i ∈ U ↔ v ∈ S) := by
  let U := univ.filter fun z => ∃ e i v, Touch a b x e i ∧ Touch l r y (j e) v ∧
    v ∈ S ∧ Outside a b x i z
  refine ⟨U,?_,?_⟩
  · intro e he hf
    simp only [U,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨d,i,v,hd,hv,hz,ho⟩ => ⟨d,i,v,hd,hv,hz,fun A hA =>
      (ho A hA).trans (hA e he hf)⟩,fun ⟨d,i,v,hd,hv,hz,ho⟩ =>
      ⟨d,i,v,hd,hv,hz,fun A hA => (ho A hA).trans (hA e he hf).symm⟩⟩
  intro e i v he hv
  simp only [U,mem_filter,mem_univ,true_and]
  refine ⟨?_,fun hm => ⟨e,i,v,he,hv,hm,fun _ _ => Iff.rfl⟩⟩
  rintro ⟨f,z,u,hf,hu,hm,ho⟩
  obtain ⟨w,t,hw,ht,hst⟩ := h.route _ _ _ _ hf he ho
  have eq : w = u := by unfold Touch at hw hu; grind
  have eq' : t = v := by unfold Touch at ht hv; grind
  subst w t
  exact (hst S hs).mp hm

omit [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F] [Fintype X]
    [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma Station.far (h : Station a b x l r y j) {e i} (he : Touch a b x e i) :
    ∃ v, Touch l r y (j e) v := by
  obtain ⟨v,_,hv,_⟩ := h.route e e i i he he (fun _ _ => Iff.rfl)
  exact ⟨v,hv⟩

omit [Fintype D] [Fintype F] in
lemma Station.lift_colour (h : Station a b x l r y j)
    (ha : ∀ e, a e ≠ b e) (hl : ∀ f, l f ≠ r f)
    (S : Finset (Option Y))
    (hs : ∀ f, start y (picked (T.image j)) l f ≠ some y →
      stop y (picked (T.image j)) r f ≠ some y →
      (start y (picked (T.image j)) l f ∈ S ↔ stop y (picked (T.image j)) r f ∈ S)) :
    ∃ U : Finset (Option X), (∀ e, start x (picked T) a e ≠ some x →
      stop x (picked T) b e ≠ some x →
      (start x (picked T) a e ∈ U ↔ stop x (picked T) b e ∈ U)) ∧
      (none ∈ U ↔ none ∈ S) ∧ ∀ e i v, Touch a b x e i → Touch l r y (j e) v →
        (some i ∈ U ↔ some v ∈ S) := by
  let R := univ.filter fun i => some i ∈ S
  obtain ⟨U,hU,hc⟩ := h.colour R (by
    intro f hf hg
    simpa [R,start,stop,move,hf,hg] using hs (some f)
      (by simp [start,move,hf]) (by simp [stop,move,hg]))
  let A := univ.filter fun i : Option X => i.elim (none ∈ S) (· ∈ U)
  have h₀ : none ∈ A ↔ none ∈ S := by simp [A]
  have hm (i) : some i ∈ A ↔ i ∈ U := by simp [A]
  have h₁ (e i v) (he : Touch a b x e i) (hv : Touch l r y (j e) v) :
      some i ∈ A ↔ some v ∈ S := by simpa [R] using (hm i).trans (hc e i v he hv)
  refine ⟨A,?_,h₀,h₁⟩
  rintro (_|e) hx hy
  · simp [stop] at hy
  have hh := ha e
  have hj := hl (j e)
  have hp : picked (T.image j) (j e) = picked T e := by simp [picked,j.injective.mem_finset_image]
  have hs' := hs (some (j e))
  simp only [start,stop,move,hp,h.left,h.right] at hs'
  simp only [start,stop,move] at hx hy ⊢
  by_cases h' : a e = x
  · have hb : b e ≠ x := by grind
    have ha' : l (j e) = y := (h.left e).mpr h'
    have hb' : r (j e) ≠ y := by grind
    have hu := h₁ e (b e) (r (j e)) (.inl ⟨h',rfl⟩) (.inl ⟨ha',rfl⟩)
    grind
  by_cases h'' : b e = x
  · have hb' : r (j e) = y := (h.right e).mpr h''
    have ha' : l (j e) ≠ y := by grind
    have hu := h₁ e (a e) (l (j e)) (.inr ⟨h'',rfl⟩) (.inr ⟨hb',rfl⟩)
    grind
  simpa [h',h'',hm] using hU e h' h''

end Gap.Source
