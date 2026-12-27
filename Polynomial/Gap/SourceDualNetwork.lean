import Gap.SourceDual

/-! Restore physical terminals after orienting toward the temporary
sink. The only use of the exterior link is to test connectivity and
safety. No fictitious edge is present in the sampled graph. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Links Circle.Stem
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p a c : V} {A B : E → V} {f : V → ℕ}

namespace Dual
variable {L : Exterior X V D} (h : Dual G c p a A B f)
include h

omit [Fintype X] [Fintype D] in
theorem expanded_loopless (L : Exterior X V D) :
    ∀ e, L.tail A e ≠ L.head B e := by
  rintro (e|e)
  · have := L.loopless e
    simp only [Exterior.tail,Exterior.head,Sum.elim_inl,Exterior.attach]
    split_ifs <;> grind
  exact fun he => h.loopless _ (inr.inj he)

omit [Fintype D] in
theorem expanded_safe (hl : L.Linked p a) : noBridge (L.tail A) (L.head B) := by
  intro S e he he'
  let T := univ.filter fun i : V => (inr i : X ⊕ V) ∈ S
  have ht (i) : i ∈ T ↔ (inr i : X ⊕ V) ∈ S := by simp [T]
  cases e with
  | inr d =>

    by_cases hex : ∃ j, (L.attach L.a j ∈ S ↔ L.attach L.b j ∉ S)
    · obtain ⟨j,hj⟩ := hex
      exact ⟨inl j,by simp,hj⟩
    have hlink : p ∈ T ↔ a ∈ T := by
      rw [ht,ht]
      exact hl.same S (fun _ => True) trivial trivial (fun _ => trivial)
        (fun e _ _ => by by_contra h'; exact hex ⟨e,by tauto⟩)
    obtain ⟨j,hj,hj'⟩ := h.second T hlink d ((ht _).mpr he) (fun h => he' ((ht _).mp h))
    exact ⟨inr j,fun h => hj (inr.inj h),by simpa only [ht,Exterior.tail,Exterior.head,Sum.elim_inr] using hj'⟩
  | inl d =>
    by_cases hex : ∃ j, (A j ∈ T ↔ B j ∉ T)
    · obtain ⟨j,hj⟩ := hex
      exact ⟨inr j,by simp,by simpa only [ht,Exterior.tail,Exterior.head,Sum.elim_inr] using hj⟩
    have same (i : V) : i ∈ T ↔ p ∈ T := by

      apply h.region.constant (· ∈ T)
      intro u v hu he
      obtain ⟨e,he'⟩ := h.complete u v hu he
      have hh : A e ∈ T ↔ B e ∈ T := by by_contra h'; exact hex ⟨e,by tauto⟩
      grind
    let R := univ.filter fun i => (if i = L.z then inr p else inl i) ∈ S
    have old (a : D → X) (j : D) : L.attach a j ∈ S ↔ a j ∈ R := by
      simp only [R,mem_filter,mem_univ,true_and,Exterior.attach]
      split
      · simpa only [ht] using same (L.site j)
      · rfl
    obtain ⟨j,hj,hj'⟩ := L.safe R d ((old _ _).mp he) (fun h => he' ((old _ _).mpr h))
    refine ⟨inl j,fun h => hj (inl.inj h),?_⟩
    change L.attach L.a j ∈ S ↔ L.attach L.b j ∉ S
    rwa [old,old]


omit [Fintype D] in
theorem inside (hl : L.Linked p a) (i : V) (hi : Inner p a i) (j k : V)
    (hj : j ≠ i) (hk : k ≠ i) :
    Outside (L.tail A) (L.head B) (inr i) (inr j) (inr k) := by
  intro S hS
  have hp := hl.same S (· ≠ inr i) (by simp [hi.1.symm]) (by simp [hi.2.symm])
    (fun x => by simp) (fun e => hS (inl e))
  apply h.region.avoid hi (fun x => inr x ∈ S) hp _ j k hj hk
  intro u v hu hv he
  by_cases h' : Inner p a u ∨ Inner p a v
  · obtain ⟨e,he'⟩ := h.complete u v h' he
    have hh : inr (A e) ∈ S ↔ inr (B e) ∈ S :=
      hS (inr e) (fun h => by have : A e = i := inr.inj h; grind)
        (fun h => by have : B e = i := inr.inj h; grind)
    grind
  unfold Inner at h'
  grind

omit [Fintype D] in
private theorem at_source (hl : L.Linked p a) (hc : L.Effective c) (e : E) (he : A e = c) :
    Safe (L.tail A) (L.head B) (inr c) (marked (X:=X) A (inr c)) := by
  obtain ⟨d,g,x,y,hd,hg,hx,hy,ho⟩ := hc
  have touch (d : D) (x : X) (ht : Touch L.a L.b L.z d x) :
      Touch (L.tail A) (L.head B) (inr (L.site d)) (inl d) (inl x) := by
    have := L.loopless d
    unfold Touch at ht
    simp only [Exterior.tail,Exterior.head,Sum.elim_inl,Touch,Exterior.attach]
    split_ifs <;> grind
  have hxd := touch d x hx
  rw [hd] at hxd
  refine ⟨inr e,inl d,inr (B e),inl x,by simp [marked,he],rfl,Or.inl ⟨congrArg inr he,rfl⟩,
    hxd,?_⟩
  intro S hS
  have h₁ := h.inside hl c h.source (B e) (L.site g) (fun h' => h.loopless e (he.trans h'.symm)) hg S hS
  have h₂ : inr (L.site g) ∈ S ↔ inl y ∈ S := by
    rcases touch g y hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa only [h₁,h₂] using hS (inl g) (by rw [h₁];simpa) (by rw [h₂];simp)
    · simpa only [h₁,h₂] using (hS (inl g) (by rw [h₂];simp) (by rw [h₁];simpa)).symm
  have h₃ : inl x ∈ S ↔ inl y ∈ S := by
    let R := univ.filter fun j : X => inl j ∈ S
    have ht (j : X) : j ∈ R ↔ inl j ∈ S := by simp [R]
    rw [← ht,← ht]
    apply ho
    intro l ha hb
    rw [ht,ht]
    simpa [Exterior.tail,Exterior.head,Exterior.attach,ha,hb] using
      hS (inl l) (by simp [Exterior.tail,Exterior.attach,ha])
        (by simp [Exterior.head,Exterior.attach,hb])
  exact h₁.trans (h₂.trans h₃.symm)

omit [Fintype D] in
theorem split_safe (hl : L.Linked p a) (hc : L.Effective c) :
    ∀ i ∈ pairs (X:=X) A, Safe (L.tail A) (L.head B) i (marked A i) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hd := (mem_filter.mp hi).2
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (exits A i).card by omega)
  have he' := (mem_filter.mp he).2
  by_cases hi' : i = c
  · rw [hi']; exact h.at_source hl hc e (he'.trans hi')
  have hip : Inner p a i := he' ▸ h.tails e
  obtain ⟨d,hd'⟩ := h.up i hi' hip
  have ht : A d ≠ i := fun h' => h.loopless _ (h'.trans hd'.symm)
  exact ⟨inr e,inr d,inr (B e),inr (A d),by simp [marked,he'],by simp [marked,ht],
    Or.inl ⟨congrArg inr he',rfl⟩,Or.inr ⟨congrArg inr hd',rfl⟩,
    h.inside hl i hip _ _ (fun h' => h.loopless _ (he'.trans h'.symm)) ht⟩

end Dual
end Gap.Source
