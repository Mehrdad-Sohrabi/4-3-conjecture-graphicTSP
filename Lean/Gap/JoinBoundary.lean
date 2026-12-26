import Gap.JoinStation

/-! # Reading the quotient law off the common sample -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly _root_.Gap.Collapse
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M}

namespace Hybrid
variable (H : Hybrid X)

open Source

lemma diff_groups (e : H.Edge) (hne : group (H.l e) ≠ group (H.r e)) :
    ∃ d, H.embed d = e := by
  have ne : group (H.left e) ≠ group (H.right e) := by
    unfold l r at hne
    split at hne <;> grind
  unfold left right at ne
  rw [H.group_fold,H.group_fold] at ne
  rcases e with ⟨(i|s),he⟩
  · change part M (H.A i) ≠ part M (X.b i) at ne
    rw [H.dir.same] at ne
    rcases i with e|d
    · exact (ne (internal.mp e.property.1).2).elim
    exact ⟨d,Subtype.ext rfl⟩
  exact (ne rfl).elim

lemma boundary (C : H.Edge → Bool) (he : ∀ v, Even (chosen H.l H.r C v)) (k : Member M) :
    Even (chosen X.firstEnd X.lastEnd (C ∘ H.embed) k) := by
  let S := univ.filter (fun v : Point M => group v = k)
  have hm (v) : v ∈ S ↔ group v = k := by simp [S]
  let f (e : H.Edge) := (if H.l e ∈ S then (C e).toNat else 0) +
        (if H.r e ∈ S then (C e).toNat else 0)
  have ht : Even (∑ e, f e) := cut_parity H.orient.loopless he S
  let T := univ.image H.embed
  have hc : Even (∑ e ∈ Tᶜ, f e) := by
    apply even_sum
    intro e h
    have hn : group (H.l e) = group (H.r e) := by
      by_contra hne
      obtain ⟨d,rfl⟩ := H.diff_groups _ hne
      exact mem_compl.mp h (mem_image_of_mem _ (mem_univ _))
    unfold f
    simp only [hm,hn]
    exact ⟨_,rfl⟩
  rw [← sum_add_sum_compl T f,Nat.even_add] at ht
  have h := ht.mpr hc
  unfold T at h
  rw [sum_image H.embed.injective.injOn] at h
  unfold chosen inc
  rw [filter_filter,card_filter]
  convert h using 1
  apply sum_congr rfl
  intro e _
  have hn : X.firstEnd e ≠ X.lastEnd e := Contraction.loopless e.val
  unfold f
  simp only [hm,(H.matchEnds e).1,(H.matchEnds e).2,Function.comp_apply]
  rcases Bool.eq_false_or_eq_true (C (H.embed e)) with hh|hh <;> simp [hh]; split_ifs <;> grind

lemma outer {I : Type} [Fintype I] {w : I → ℝ} {C : I → H.Edge → Bool}
    (h : Law H.l H.r w C) : Law X.firstEnd X.lastEnd w (fun i => C i ∘ H.embed) :=
  ⟨h.pos,h.prob,fun i => H.boundary _ (h.even i),fun e => h.marginal (H.embed e)⟩

end Hybrid
end Gap.Ear.Wiring

