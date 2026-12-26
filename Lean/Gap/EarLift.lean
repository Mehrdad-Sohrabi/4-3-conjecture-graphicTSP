import Gap.EarNetwork

/-!
# Outside connections and lifting the earlier reached set

Both contacts with the root have connected far ends after deleting
the root. The two central exits have connected far ends after deleting
the center. Expanding the reached set preserves bridgelessness.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V W E : Type} {G : SimpleGraph V} {s t q x y : V} {l m : List V}

lemma arm_before (q : V) (l : List V) (c : V → Prop)
    (hc : ∀ i, i.val + 1 < l.length → (c (src q l i) ↔ c (dst q l i))) :
    ∀ i, c (src q l i) ↔ c q := by
  rintro ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih => exact (hc ⟨i,by omega⟩ hi).symm.trans (ih (by omega))

lemma arm_after (q : V) (p : Route G x s l) (c : V → Prop)
    (hc : ∀ i, 0 < i.val → (c (src q l i) ↔ c (dst q l i))) :
    ∀ i, c (dst q l i) ↔ c s := by
  have all (j : Fin (l.length+1)) (hj : 0 < j.val) : c (point q l j) ↔ c s := by
    induction j using Fin.reverseInduction with
    | last => rw [point_last q p]
    | cast i ih => exact (hc i hj).trans (ih (by simp))
  exact fun i => all i.succ (by simp)

lemma contacts_connected (h : Turn G s t q x y l m) (c : V → Prop)
    (hc : ∀ e, target q l m e ≠ s → target q l m e ≠ t →
      (c (source q l m e) ↔ c (target q l m e))) :
    ∀ e, c (source q l m e) ↔ c q := by
  rintro (i|i)
  · apply arm_before q l c _ i
    intro j hj
    apply hc (.inl j)
    · intro he
      have eq : j.succ = Fin.last _ := point_inj h.nodup₁ h.avoids₁
        (Eq.trans he (point_last q h.left).symm)
      have := congrArg (@Fin.val (l.length+1)) eq
      simp at this
      omega
    · intro he
      have he' : dst q l j = t := he
      exact h.disjoint (dst_mem q l j) (he'.symm ▸ h.right.last)
  · apply arm_before q m c _ i
    intro j hj
    apply hc (.inr j)
    · intro he
      have he' : dst q m j = s := he
      exact h.disjoint h.left.last (he' ▸ dst_mem q m j)
    · intro he
      have eq : j.succ = Fin.last _ := point_inj h.nodup₂ h.avoids₂
        (Eq.trans he (point_last q h.right).symm)
      have := congrArg (@Fin.val (m.length+1)) eq
      simp at this
      omega

lemma exits_connected (h : Turn G s t q x y l m) (c : V → Prop) (hst : c s ↔ c t)
    (hc : ∀ e, source q l m e ≠ q → (c (source q l m e) ↔ c (target q l m e))) :
    ∀ e, c (target q l m e) ↔ c s := by
  rintro (i|i)
  · apply arm_after q h.left c _ i
    intro j hj
    exact hc (.inl j) (fun he => by
      have hh := (h.center _).mp he
      simp only [Sum.inl.injEq,reduceCtorEq,or_false] at hh
      rw [hh] at hj
      contradiction)
  · refine Iff.trans (arm_after q h.right c ?_ i) hst.symm
    intro j hj
    exact hc (.inr j) (fun he => by
      have hh := (h.center _).mp he
      simp only [Sum.inr.injEq,reduceCtorEq,false_or] at hh
      rw [hh] at hj
      contradiction)

/-- The two target vertices need not be identified physically. A route
between their images in the previous network suffices. -/
lemma Turn.lift [Fintype W] (h : Turn G s t q x y l m) (f : V → W)
    (a b : E → W) (hb : noBridge a b)
    (old : ∀ c : W → Prop, (∀ e, c (a e) ↔ c (b e)) → (c (f s) ↔ c (f t))) :
    noBridge (Sum.elim a (f ∘ source q l m)) (Sum.elim b (f ∘ target q l m)) := by
  intro S e hs ht
  cases e with
  | inl e =>
    obtain ⟨d,hne,hc⟩ := hb S e hs ht
    exact ⟨.inl d,fun h => hne (Sum.inl.inj h),hc⟩
  | inr e =>
    by_cases he : ∀ d, a d ∈ S ↔ b d ∈ S
    · let p (x) := decide (f x ∈ S)
      have hp : p s = p t := by simp [p,old (fun w => w ∈ S) he]
      obtain ⟨d,hne,hc⟩ := h.attached p hp {true} e
        (by simpa [p] using (show f (source q l m e) ∈ S from hs))
        (by simpa [p] using (show f (target q l m e) ∉ S from ht))
      exact ⟨.inr d,fun h => hne (Sum.inr.inj h),by simpa [p] using hc⟩
    push Not at he
    obtain ⟨d,hd⟩ := he
    exact ⟨.inl d,by simp,by change a d ∈ S ↔ b d ∉ S; tauto⟩

end Gap.Ear
