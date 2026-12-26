import Gap.EarGuardRoot

/-! # Split each private block parent along whole sites -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V}

def Compatible (R : Rims L) (old : Requests V E) :=
  ∀ K q, Attached L q K → Respects R K q (old K)

omit [DecidableEq V] in
lemma attached_unique {K : Finset V} {i j : V}
    (hi : Attached L i K) (hj : Attached L j K) {e : E} (he : boundary L K e) : i = j := by
  obtain ⟨u,hu,v,hv,h⟩ := he
  have hg : (graph L).Adj u v := ⟨ne_of_mem_of_not_mem hu hv,e,h⟩
  exact (hi.2.2 _ hu _ hv hg).symm.trans (hj.2.2 _ hu _ hv hg)

lemma keep [Fintype E] (hs : Step R K U B old new) (ho : Compatible R old) :
    ∃ new, Step R K U B old new ∧ Compatible R new := by
  obtain ⟨hp,hs,hw,hl,hr,_,hc⟩ := hs
  cases hc with
  | two C h =>
    exact ⟨old,⟨hp,hs,hw,hl,hr,no_updates _ _ _,.two C h⟩,ho⟩
  | three h ht hh =>
    exact ⟨old,⟨hp,hs,hw,hl,hr,no_updates _ _ _,.three h ht hh⟩,ho⟩
  | @one D q C h =>
    obtain ⟨hne,h⟩ := h
    rcases h with h|h|⟨H,hh,hreq,t,ht,ht',he⟩
    · exact ⟨old,⟨hp,hs,hw,hl,hr,no_updates _ _ _,.one C ⟨hne,.inl h⟩⟩,ho⟩
    · exact ⟨old,⟨hp,hs,hw,hl,hr,no_updates _ _ _,.one C ⟨hne,.inr (.inl h)⟩⟩,ho⟩
    let g (S : Finset V) := if S = H then new H else old S
    have hH : g H = new H := ite_eq_left rfl
    refine ⟨g,⟨hp,hs,hw,hl,hr,?_,.one C ⟨hne,.inr (.inr ⟨H,hh,hH.symm ▸ hreq,t,ht,ht',?_⟩)⟩⟩,?_⟩
    · intro S
      by_cases hh' : S = H
      · subst S
        exact .inr ⟨hh.1.trans sdiff_subset,hH.symm ▸ hreq⟩
      exact .inl (ite_eq_right hh').symm
    · rw [hH]; exact he
    intro S i hi
    by_cases hS : S = H
    · subst S
      rw [hH]
      intro a ha b hb
      have hi' := attached_unique hi hh.attached ha
      subst i
      intro hab
      exact Bool.eq_iff_iff.mpr ((he a).trans ((by rw [hab] : (R q.val).port a = t ↔
        (R q.val).port b = t).trans (he b).symm))
    rw [show g S = old S from ite_eq_right hS]
    exact ho S i hi

variable [Fintype V]

lemma compatible (ha : Access L T) (hR : ∀ x ∈ T, Adequate (R x))
    (hs : ∀ i j, i ≠ j → Adequate (R i)) :
    ∃ old, Valid L T old ∧ Compatible R old := by
  have h (S : Finset V) : ∃ side, (S ⊆ T → S.Nonempty → Request L S side) ∧
      ∀ q, Attached L q S → Respects R S q side := by
    by_cases hq : ∃ q, Attached L q S
    · obtain ⟨q,hq⟩ := hq
      obtain ⟨x,hx⟩ := hq.1
      obtain ⟨a,b,ha,hb,hne⟩ := (hs q x (ne_of_mem_of_not_mem hx hq.2.1).symm).two S hq
      refine ⟨fun e => decide ((R q).port e = (R q).port a),?_,?_⟩
      · intro _ _
        rintro (_|_)
        · exact ⟨b,hb,by simp [hne.symm]⟩
        exact ⟨a,ha,by simp⟩
      intro i hi
      obtain rfl := attached_unique hi hq ha
      intro e _ d _ he
      simp only [he]
    push Not at hq
    by_cases h : S ⊆ T ∧ S.Nonempty
    · obtain ⟨side,hr⟩ := request ha hR h.1 h.2
      exact ⟨side,fun _ _ => hr,fun i hi => (hq i hi).elim⟩
    exact ⟨fun _ => false,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim,fun i hi => (hq i hi).elim⟩
  choose old hv ho using h
  exact ⟨old,hv,ho⟩

end Gap.Ear.Layer
