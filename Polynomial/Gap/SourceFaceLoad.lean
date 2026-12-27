import Gap.SourceFare

/-! Local bits on a member may be recovered from the physical matrix.
Insert its parity at the internal labels and retain the common exterior
bits at every outgoing or incoming label. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
    (X : Wiring M G) {k : Member M}

def exteriorBits (k : Member M) (C : ↥X.labels → Bool) (d : Shell.Edge X.a X.b (fiber k)) :=
  Sum.elim (fun _ => false) C d.val

def faceBits (k : Member M) (C : ↥X.labels → Bool) (m : ↥(fiber k) → ↥(fiber k) → ℕ) :=
  Shell.put (X.exteriorBits k C) m

lemma faceBits_old (C : ↥X.labels → Bool) (m : ↥(fiber k) → ↥(fiber k) → ℕ) (d : ↥X.labels) :
    X.faceBits k C m (.inr d) = C d := by
  have hn : ¬ (X.a (.inr d) ∈ fiber k ∧ X.b (.inr d) ∈ fiber k) :=
    fun h => X.unequal _ ((mem_fiber.mp h.1).trans (mem_fiber.mp h.2).symm)
  exact Shell.old (X.exteriorBits k C) m ⟨.inr d,hn⟩

lemma face_iff (d : ↥X.labels) (v : ↥(fiber k)) :
    d ∈ inc X.firstEnd X.lastEnd k ∧ (X.face k).site d = v ↔
      X.start d = v.val ∨ X.stop d = v.val := by
  have hv := mem_fiber.mp v.property
  have hn := X.unequal d
  constructor
  · rintro ⟨hd,hv⟩
    have hh := X.face_step d hd
    rw [hv] at hh
    exact hh.imp (fun h => h.1.symm) (fun h => h.1.symm)
  intro he
  have hd : d ∈ inc X.firstEnd X.lastEnd k := (X.step_inc d).mpr (by grind)
  refine ⟨hd,?_⟩
  apply Subtype.ext
  have hh := X.face_step d hd
  simp only [mem_fiber] at hh
  grind

lemma face_load {C : ↥X.labels → Bool} {B : X.Wire → Bool} (h : ∀ d, B (.inr d) = C d)
    (v : ↥(fiber k)) :
    (X.face k).load C v =
      ((inc X.a X.b v.val).filter fun e => ¬(X.a e ∈ fiber k ∧ X.b e ∈ fiber k) ∧ B e).card := by
  apply card_bij (fun d _ => Sum.inr d)
  · intro d hd
    obtain ⟨hi,hv,hh⟩ := mem_filter.mp hd
    have hn : ¬ (X.a (.inr d) ∈ fiber k ∧ X.b (.inr d) ∈ fiber k) :=
      fun h => X.unequal _ ((mem_fiber.mp h.1).trans (mem_fiber.mp h.2).symm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(X.face_iff d v).mp ⟨hi,hv⟩⟩,
      hn,(h d).trans hh⟩
  · exact fun _ _ _ _ hh => Sum.inr.inj hh
  intro e he
  obtain ⟨hi,hn,hh⟩ := mem_filter.mp he
  have hm := (mem_filter.mp hi).2
  cases e with
  | inl d =>
    have hv := mem_fiber.mp v.property
    have he : part M (X.a (.inl d)) = part M (X.b (.inl d)) := (internal.mp d.property.1).2
    simp only [mem_fiber] at hn
    grind
  | inr d =>
    obtain ⟨hi,hv⟩ := (X.face_iff d v).mpr hm
    exact ⟨d,mem_filter.mpr ⟨hi,hv,(h d).symm.trans hh⟩,rfl⟩

lemma face_even {C : ↥X.labels → Bool} {B : X.Wire → Bool} (h : ∀ d, B (.inr d) = C d)
    (v : ↥(fiber k)) : Even (chosen X.a X.b B v.val) ↔
      (Even (marks X.a X.b (fiber k) B v.val) ↔ Even ((X.face k).load C v)) := by
  rw [← Nat.even_add,X.face_load h]
  have he : chosen X.a X.b B v.val = marks X.a X.b (fiber k) B v.val +
      ((inc X.a X.b v.val).filter fun e => ¬(X.a e ∈ fiber k ∧ X.b e ∈ fiber k) ∧ B e).card := by
    simp only [chosen,marks,Missing.inner,card_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> grind
  rw [he]

lemma face_valid {C : ↥X.labels → Bool} {m : ↥(fiber k) → ↥(fiber k) → ℕ}
    (hs : ∀ i j, m i j = m j i) (hg : ∀ i j, ¬ (inside k).Adj i j → m i j = 0)
    (hp : ∀ v, Even (deg m v + (X.face k).load C v)) :
    (∀ v, v ∈ fiber k → Even (chosen X.a X.b (X.faceBits k C m) v)) ∧
      ∀ v : ↥(fiber k), Odd (marks X.a X.b (fiber k) (X.faceBits k C m) v.val) ↔
        Odd ((X.face k).load C v) := by
  have hh (v : ↥(fiber k)) : Even (marks X.a X.b (fiber k) (X.faceBits k C m) v.val) ↔
      Even ((X.face k).load C v) := by
    rw [faceBits,X.put_marks _ _ hs hg]
    exact (Nat.even_add.mp (even_mark (m v))).trans (Nat.even_add.mp (hp v))
  refine ⟨fun v hv => (X.face_even (X.faceBits_old C m) ⟨v,hv⟩).mpr (hh _),?_⟩
  intro v
  rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd]
  exact not_congr (hh v)

end Gap.Ear.Wiring
