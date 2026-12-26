import Gap.PivotBypass

/-! # Which outside paths are preserved by changing the tail of an exit? -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

namespace Redirect
variable (h : X.Redirect A)
include h

lemma lower_safe (hc : Subcubic M) {P : X.Wire → Bool}
    (hf : ∀ e, A e = v ↔ X.a e = v) (hs : Safe A X.b v P) : Safe X.a X.b v P := by
  have h₀ : X.Redirect X.a := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have lift {e : X.Wire} {x} (ht : Touch A X.b v e x) :
      ∃ y, Touch X.a X.b v e y ∧ Outside X.a X.b v y x := by
    rcases ht with ⟨ha,hb⟩|⟨hb,rfl⟩
    · exact ⟨_,.inl ⟨(hf _).mp ha,hb⟩,fun _ _ => Iff.rfl⟩
    exact ⟨_,.inr ⟨hb,rfl⟩,h₀.avoid hc (h.same e).symm (hb ▸ (X.physical e).ne) (hb ▸ h.loopless e)⟩
  obtain ⟨e,d,i,j,he,hd,hi,hj,hw⟩ := hs
  obtain ⟨u,hu,hi'⟩ := lift hi
  obtain ⟨w,hw',hj'⟩ := lift hj
  refine ⟨e,d,u,w,he,hd,hu,hw',fun S hS => (hi' S hS).trans (Iff.trans ?_ (hj' S hS).symm)⟩
  apply hw
  intro f ha hb
  have hn := mt (hf f).mpr ha
  exact (h₀.avoid hc (h.same f) ha hn S hS).trans (hS f hn hb)

omit [DecidableEq V] in
lemma around (hv : part M v = k) (hi : part M x ≠ k) (hj : part M y ≠ k)
    (ho : X.Away k (part M x) (part M y)) : Outside A X.b v x y := by
  intro S hs
  let T := S.image (part M)
  have mem (x : V) (hx : part M x ≠ k) : part M x ∈ T ↔ x ∈ S := by
    refine ⟨fun hh => ?_,mem_image_of_mem _⟩
    obtain ⟨u,hu,he⟩ := mem_image.mp hh
    exact (h.constant_off hs he.symm (by rwa [hv])).mpr hu
  rw [← mem x hi,← mem y hj]
  apply ho
  intro e h₁ h₂
  change part M e.val.val.1 ≠ k at h₁
  change part M e.val.val.2 ≠ k at h₂
  change part M e.val.val.1 ∈ T ↔ part M e.val.val.2 ∈ T
  have he := X.original e
  change X.a (.inr e) = e.val.val.1 ∧ X.b (.inr e) = e.val.val.2 ∨
    X.a (.inr e) = e.val.val.2 ∧ X.b (.inr e) = e.val.val.1 at he
  have ha : part M (A (.inr e)) ≠ k := by rw [h.same]; grind
  have hb : part M (X.b (.inr e)) ≠ k := by grind
  have hh : part M (A (.inr e)) ∈ T ↔ part M (X.b (.inr e)) ∈ T := by
    rw [mem _ ha,mem _ hb]
    apply hs <;> grind
  rw [h.same] at hh
  grind


lemma both_safe (hc : Subcubic M) (hv : v ∈ fiber k) (hu : X.Through k)
    (hm : ∀ e ∈ X.outs k, A e = v) :
    Safe A X.b v (fun e => decide (e ∈ X.outs k)) := by
  obtain ⟨e,d,he,hd,hw⟩ := hu
  have he' : part M (X.stop e) ≠ k := fun h => X.unequal e (he.trans h.symm)
  have hd' : part M (X.start d) ≠ k := fun h => X.unequal d (h.trans hd.symm)
  have hin := (X.outgoing_iff _).mpr he
  have had : part M (A (.inr d)) = part M (X.start d) := h.same _
  have ht := h.around (mem_fiber.mp hv) he' (by rw [had]; exact hd' : part M (A (.inr d)) ≠ k)
    (by rwa [had])
  by_cases hx : X.stop d = v
  · exact ⟨.inr e,.inr d,X.stop e,A (.inr d),decide_eq_true hin,decide_eq_false
      (mt (X.outgoing_iff _).mp hd'),.inl ⟨hm _ hin,rfl⟩,.inr ⟨hx,rfl⟩,ht⟩
  have hk : ¬ Contraction.Plain k := fun hh => hx (hh _ _ hd (mem_fiber.mp hv))
  have hdeg := degree (M:=M) (i:=v) (by rwa [mem_fiber.mp hv])
  rw [← X.inner_card k _ hv] at hdeg
  change 2 ≤ (X.insideAt k v).card at hdeg
  rw [← h.inner_eq] at hdeg
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hdeg)
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hf
  have hu : ∃ u ∈ fiber k, u ≠ v ∧ Touch A X.b v f u := by
    rcases (mem_filter.mp hi).2 with ha|hb
    · exact ⟨_,h₂,ha ▸ (h.loopless f).symm,.inl ⟨ha,rfl⟩⟩
    exact ⟨_,h₁,hb ▸ (h.loopless f),.inr ⟨hb,rfl⟩⟩
  obtain ⟨u,hu,hne,hf'⟩ := hu
  have hf₀ : f ∉ X.outs k := fun hf => (mem_filter.mp hf).2.2 h₂
  have hi := h.avoid hc (hd.trans (mem_fiber.mp hu).symm) hx hne
  refine ⟨.inr e,f,X.stop e,u,decide_eq_true hin,decide_eq_false hf₀,
    .inl ⟨hm _ hin,rfl⟩,hf',?_⟩
  intro S hS
  have hz : A (.inr d) ≠ v := fun h => hd' (had.symm.trans ((congrArg _ h).trans (mem_fiber.mp hv)))
  exact (ht S hS).trans ((hS (.inr d) hz hx).trans (hi S hS))

end Redirect
end Gap.Ear.Wiring
