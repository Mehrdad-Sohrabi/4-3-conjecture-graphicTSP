import Gap.AdaptiveInduced

/-! # The simultaneous matching on two induced cycles, without parity assumptions

Both cycles have spares of both statuses outside the distinguished
label. This statement is independent of the orientation and the lengths
of the subdivision chains.
-/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Obstruction
open scoped Classical
variable {J : MGraph} {b d e : J.Edge} {z c : ℕ} {S T : Finset ℕ} {M : J.Edge → Prop}

def OtherSpare (S : Finset ℕ) (b : J.Edge) (F : J.Edge → Prop) : Prop :=
  ∃ f, Crosses J S.toList f ∧ f ≠ b ∧ F f

def MixedBoundary (S : Finset ℕ) (b : J.Edge) (M : J.Edge → Prop) : Prop :=
  OtherSpare S b M ∧ OtherSpare S b (fun f => ¬ M f)

namespace InducedRim

lemma parity {k : ℕ} {F : J.Edge → Prop} (h : Primitive J) (hc : Crosses J S.toList b)
    (hk : ∀ v ∈ S, degIn J F v = k) (ht : Odd (S.card * k) ↔ ¬ F b) : OtherSpare S b F := by
  by_contra hn
  unfold OtherSpare at hn
  have eq : (univ.filter fun f => F f ∧ ((J.ends f).1 ∈ S ↔ (J.ends f).2 ∉ S)) =
      (if F b then {b} else ∅) := by
    ext f
    simp only [Crosses,mem_toList] at hc hn
    simp only [mem_filter,mem_univ,true_and]
    split_ifs <;> simp only [mem_singleton,notMem_empty] <;> grind
  have hh := sum_degIn h.wf.fst_ne_snd F S
  rw [sum_congr rfl hk,sum_const,smul_eq_mul,eq] at hh
  rw [Nat.odd_iff] at ht
  by_cases hf : F b
  · rw [ite_eq_left hf,card_singleton] at hh
    exact ht.mp (by omega) hf
  · rw [ite_eq_right hf,card_empty] at hh
    have := ht.mpr hf
    omega

variable (H : InducedRim J S)
include H

lemma absent (h : Primitive J) (hc : Crosses J S.toList b)
    (hM : IsPerfectMatching J M) (hb : ¬ M b) : OtherSpare S b (fun f => ¬ M f) := by
  apply parity (k := 2) h hc
  · intro v hv
    have hv' := H.verts h.wf _ hv
    have hh := TwoThirds.degIn_not_add (K := J) M v
    rw [hM v hv',h.cubic v hv'] at hh
    omega
  · rw [Nat.odd_iff]
    exact iff_of_false (by omega) (by tauto)

lemma present (h : Primitive J) (hc : Crosses J S.toList b)
    (hM : IsPerfectMatching J M) (ht : Odd S.card ↔ ¬ M b) : OtherSpare S b M :=
  parity (k := 1) h hc (fun v hv => hM _ (H.verts h.wf _ hv)) (by simpa using ht)

/-- Two disjoint 2-regular induced shores joined by b support a simultaneous
matching with both spare statuses, excluding b itself on each shore. -/
theorem simultaneous (K : InducedRim J T) (h : Primitive J) (hs : SimpleStars J)
    (hd : Disjoint S T) (hb : Joins b z c) (hz : z ∈ S) (hc : c ∈ T) :
    ∃ M, IsPerfectMatching J M ∧ MixedBoundary S b M ∧ MixedBoundary T b M := by
  have hrev : Joins b c z := Or.symm hb
  have hz' := disjoint_left.mp hd hz
  have hc' := disjoint_left.mp hd.symm hc
  have h₁ := cross hb hz hc'
  have h₂ := cross hrev hc hz'
  obtain ⟨d,hbd,hd',hsd,p⟩ := H.arm h hs hb hz hc'
  obtain ⟨e,hbe,he',hse,q⟩ := K.arm h hs hrev hc hz'
  by_cases ho : Odd S.card
  · obtain ⟨M,hM,hm,he⟩ := (hse.second h hs).matching h
    exact ⟨M,hM,⟨H.present h h₁ hM (iff_of_true ho hm),H.absent h h₁ hM hm⟩,
      ⟨e,he',Ne.symm hbe,he⟩,K.absent h h₂ hM hm⟩
  by_cases ho' : Odd T.card
  · obtain ⟨M,hM,hm,hdm⟩ := (hsd.second h hs).matching h
    exact ⟨M,hM,⟨⟨d,hd',Ne.symm hbd,hdm⟩,H.absent h h₁ hM hm⟩,
      K.present h h₂ hM (iff_of_true ho' hm),K.absent h h₂ hM hm⟩
  by_cases hde : d = e
  · subst e
    obtain ⟨M,hM,hm,hdm⟩ := (hsd.second h hs).matching h
    exact ⟨M,hM,⟨⟨d,hd',Ne.symm hbd,hdm⟩,H.absent h h₁ hM hm⟩,
      ⟨d,he',Ne.symm hbd,hdm⟩,K.absent h h₂ hM hm⟩
  obtain ⟨P,hp⟩ := p e (other_outside hd.symm he')
  obtain ⟨Q,hq⟩ := q d (other_outside hd hd')
  have hsep : Disjoint P.rim Q.rim := by rw [hp,hq]; exact disjoint J hd
  obtain ⟨M,hM,hm,hmd,hme⟩ := even_pair h hs hb hbd hbe hde P Q hsep
  exact ⟨M,hM,⟨H.present h h₁ hM (iff_of_false ho (not_not.mpr hm)),⟨d,hd',Ne.symm hbd,hmd⟩⟩,
    K.present h h₂ hM (iff_of_false ho' (not_not.mpr hm)),⟨e,he',Ne.symm hbe,hme⟩⟩

end InducedRim
end Gap.Adaptive
