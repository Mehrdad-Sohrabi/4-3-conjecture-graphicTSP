import Gap.EarUnrestricted

/-! # A useful incoming incidence pays for a plain two-exit member -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Missing Contraction Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] {M G : SimpleGraph V}
  (X : Wiring M G) {k : Member M}

def Away (k i j : Member M) :=
  Outside (startF (Ear.host M G) X.labels) (stopF (Ear.host M G) X.labels) k i j

def Through (k : Member M) :=
  ∃ e d : ↥X.labels, part M (X.start e) = k ∧ part M (X.stop d) = k ∧
    X.Away k (part M (X.stop e)) (part M (X.start d))

lemma propagate {i j a : Member M} (h : X.Away k i a) (hi : i ≠ k) (hj : j ≠ k)
    (e : ↥X.labels) (he : (Ear.host M G).joins e.val i j) : X.Away k j a := by
  intro S hs
  apply Iff.trans _ (h S hs)
  apply Iff.symm
  apply (same_iff he (· ∈ S)).mp
  apply hs e <;> unfold Ends.joins at he <;> simp only [startF,stopF] <;> grind

lemma solo {d : ↥X.labels} (hd : part M (X.stop d) = k)
    (hu : ∀ e, part M (X.stop e) = k → e = d) : X.Through k := by
  let a := part M (X.start d)
  let S := univ.filter (fun i => i ≠ k ∧ X.Away k i a)
  have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _,fun h => X.unequal d (h.trans hd.symm),
    fun _ _ => Iff.rfl⟩
  have hk : k ∉ S := by simp [S]
  have hx (e : ↥X.labels) (he : startF (Ear.host M G) X.labels e ∈ S →
      stopF (Ear.host M G) X.labels e ∉ S)
      (hf : stopF (Ear.host M G) X.labels e ∉ S → startF (Ear.host M G) X.labels e ∈ S)
      (hne : e ≠ d) : X.Through k := by
    have he' := X.directed e
    have hs : part M (X.start e) ∈ S ↔ part M (X.stop e) ∉ S := by
      unfold startF stopF at he hf
      unfold Ends.joins at he'
      grind
    have hne' : part M (X.stop e) ≠ k := fun h => hne (hu _ h)
    have ht : part M (X.stop e) ∈ S := by
      by_contra hn
      obtain ⟨_,hh,hw⟩ := mem_filter.mp (hs.mpr hn)
      exact hn (mem_filter.mpr ⟨mem_univ _,hne',X.propagate hw hh hne' e he'⟩)
    obtain ⟨_,hh,hw⟩ := mem_filter.mp ht
    refine ⟨e,d,?_,hd,hw⟩
    by_contra hn
    exact hs.mp (mem_filter.mpr ⟨mem_univ _,hn,X.propagate hw hh hn e he'.symm⟩) ht
  have hd' : startF (Ear.host M G) X.labels d ∈ S ↔ stopF (Ear.host M G) X.labels d ∉ S := by
    have hw := X.directed d
    rw [hd] at hw
    change part M (X.start d) ∈ S at ha
    unfold startF stopF
    unfold Ends.joins at hw
    grind
  by_cases hh : startF (Ear.host M G) X.labels d ∈ S
  · obtain ⟨e,he,h⟩ := X.solid S d hh (hd'.mp hh)
    exact hx e h.mp h.mpr he
  have h : stopF (Ear.host M G) X.labels d ∈ S := not_not.mp (mt hd'.mpr hh)
  obtain ⟨e,he,h⟩ := X.solid Sᶜ d (mem_compl.mpr hh) (mt mem_compl.mp (not_not.mpr h))
  simp only [mem_compl,not_not] at h
  exact hx e (by tauto) (by tauto) he

variable [DecidableEq V]

lemma through_safe (hk : Contraction.Plain k) (h : X.Through k) (v : V) (hv : v ∈ fiber k) :
    Safe X.a X.b v (fun e => decide (e ∈ X.outs k)) := by
  obtain ⟨e,d,he,hd,hw⟩ := h
  have he' : part M (X.stop e) ≠ k := fun h => X.unequal e (he.trans h.symm)
  have hd' : part M (X.start d) ≠ k := fun h => X.unequal d (h.trans hd.symm)
  refine ⟨.inr e,.inr d,X.stop e,X.start d,decide_eq_true ((X.outgoing_iff _).mpr he),
    decide_eq_false (mt (X.outgoing_iff _).mp hd'),.inl ⟨hk _ _ he (mem_fiber.mp hv),rfl⟩,
    .inr ⟨hk _ _ hd (mem_fiber.mp hv),rfl⟩,X.apart (mem_fiber.mp hv) he' hd' hw⟩

theorem plain_through (hk : Contraction.Plain k) (hd : X.Down k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) (h : X.Through k) :
    X.pay k (base k) := by
  have hn (e : X.Wire) (ha : X.a e ∈ fiber k) (hb : X.b e ∈ fiber k) : False :=
    (X.physical e).ne (hk _ _ (mem_fiber.mp ha) (mem_fiber.mp hb))
  have hf : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hr : Missing.Ready X.a X.b (fiber k) ∅ ∅ := by
    intro v hv
    have hz : Labelled.exits X.a v = X.outs k := by
      ext e
      simp only [Labelled.exits,outs,outgoing,mem_filter,mem_univ,true_and]
      exact ⟨fun he => ⟨he.symm ▸ hv,hn e (he.symm ▸ hv)⟩,
        fun hh => hk _ _ (mem_fiber.mp hh.1) (mem_fiber.mp hv)⟩
    rw [hz]
    refine ⟨by simp only [notMem_empty,false_iff];exact ne_empty_iff_nonempty.mpr (card_pos.mp hl),
      by omega,?_⟩
    intro hh
    simp only [notMem_empty,ite_false] at hh
    exact ⟨_,by omega,hz.ge,X.through_safe hk h v hv⟩
  have hp := Accounts.ordered X.physical hd hf hr (empty_subset _) (empty_subset _)
    (fun _ => 0) (fun e ha hb => (hn e ha hb).elim)
  apply GateCan.mono hp.gate
  simp [base]

end Gap.Ear.Wiring
