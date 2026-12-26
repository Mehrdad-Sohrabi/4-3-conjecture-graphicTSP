import Gap.AdaptiveSimple
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! # A Tutte obstruction for the two even rims

Remove the two ends of the common distinguished label and forbid two
other labels. If the remaining graph has no perfect matching, the odd
components supplied by Tutte give a family of disjoint shores in the
kernel. The set B below includes the two removed vertices.
-/
noncomputable section
namespace Gap.Adaptive.Obstruction
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical

variable {J : MGraph} {b d e : J.Edge}
    {z c x y : ℕ} {I : Type} [Fintype I]

structure Barrier (J : MGraph) (z c : ℕ) (d e : J.Edge)
    (B : Finset ℕ) (O : I → Finset ℕ) : Prop where
  blocked : ∀ u ∈ B, u ∈ J.verts
  left : z ∈ B
  right : c ∈ B
  enough : B.card ≤ Fintype.card I
  odd : ∀ i, Odd (O i).card
  verts : ∀ i, ∀ v ∈ O i, v ∈ J.verts
  outside : ∀ i, ∀ v ∈ O i, v ∉ B
  unique : ∀ i j v, v ∈ O i → v ∈ O j → i = j
  together : ∀ f, f ≠ d → f ≠ e → (J.ends f).1 ∉ B → (J.ends f).2 ∉ B →
    ∀ i, ((J.ends f).1 ∈ O i ↔ (J.ends f).2 ∈ O i)

def keep (J : MGraph) (z c : ℕ) : Finset ℕ := J.verts.toFinset \ {z,c}

@[simp] lemma mem_keep (v : ℕ) : v ∈ keep J z c ↔ v ∈ J.verts ∧ v ≠ z ∧ v ≠ c := by
  simp [keep,not_or]

def reduce (J : MGraph) (z c : ℕ) (d e : J.Edge) : SimpleGraph ↥(keep J z c) where
  Adj u v := u ≠ v ∧ ∃ f, f ≠ d ∧ f ≠ e ∧ J.Incident f u.val ∧ J.Incident f v.val
  symm := ⟨by rintro u v ⟨h,f,hf,he,hu,hv⟩;exact ⟨h.symm,f,hf,he,hv,hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma incident_ends (h : Joins b z c) (u : ℕ) : J.Incident b u ↔ u = z ∨ u = c := by
  unfold MGraph.Incident
  rcases h with h|h <;> rw [h] <;> simp <;> tauto

lemma vertices (h : J.WF) (ha : Joins b z c) :
    z ∈ J.verts ∧ c ∈ J.verts ∧ z ≠ c := by
  have hl := h.fst_mem b
  have hr := h.snd_mem b
  have hn := h.fst_ne_snd b
  rcases ha with ha|ha <;> rw [ha] at hl hr hn <;> exact by grind

theorem lift_match (hs : SimpleStars J) (ha : Joins b z c) (hbd : b ≠ d) (hbe : b ≠ e)
    {M : (reduce J z c d e).Subgraph} (hM : M.IsPerfectMatching) :
    ∃ N, IsPerfectMatching J N ∧ N b ∧ ¬ N d ∧ ¬ N e := by
  let P (f : J.Edge) := f ≠ d ∧ f ≠ e ∧ ∃ u v, M.Adj u v ∧ J.Incident f u.val ∧ J.Incident f v.val
  let N (f : J.Edge) := f = b ∨ P f
  have inP {f : J.Edge} {v : ℕ} (hp : P f) (hv : J.Incident f v) :
      ∃ u w, u.val = v ∧ M.Adj u w ∧ J.Incident f w.val := by
    obtain ⟨_,_,u,w,huw,hu,hw⟩ := hp
    have hne : u.val ≠ w.val := fun hh => (M.adj_sub huw).ne (Subtype.ext hh)
    have hh : u.val = v ∨ w.val = v := by unfold MGraph.Incident at *;grind
    rcases hh with hh|hh
    · exact ⟨u,w,hh,huw,hw⟩
    · exact ⟨w,u,hh,huw.symm,hu⟩
  refine ⟨N,?_,.inl rfl,fun hh => ?_,fun hh => ?_⟩
  · intro v hv
    unfold degIn
    by_cases hv' : v = z ∨ v = c
    · refine card_eq_one.mpr ⟨b,?_⟩
      ext f
      simp only [mem_filter,mem_singleton,mem_univ,true_and]
      refine ⟨?_,fun h => h.symm ▸ ⟨Or.inl rfl,(incident_ends ha v).mpr hv'⟩⟩
      rintro ⟨hh,hi⟩
      rcases hh with rfl|hp
      · rfl
      obtain ⟨u,w,hu,_⟩ := inP hp hi
      obtain ⟨_,hn,hk⟩ := (mem_keep _).mp u.property
      grind
    let u : ↥(keep J z c) := ⟨v,(mem_keep _).mpr ⟨hv,not_or.mp hv'⟩⟩
    obtain ⟨w,hw,huniq⟩ := hM.1 (hM.2 u)
    obtain ⟨hne,f,hfd,hfe,hu,hf⟩ := M.adj_sub hw
    have hp : P f := ⟨hfd,hfe,u,w,hw,hu,hf⟩
    refine card_eq_one.mpr ⟨f,?_⟩
    ext g
    simp only [mem_filter,mem_singleton,mem_univ,true_and]
    refine ⟨?_,fun h => h.symm ▸ ⟨Or.inr hp,hu⟩⟩
    rintro ⟨hg,hgv⟩
    rcases hg with rfl|hgp
    · exact (hv' ((incident_ends ha _).mp hgv)).elim
    obtain ⟨u',w',heq,ha',hi'⟩ := inP hgp hgv
    have eu : u' = u := Subtype.ext heq
    subst u'
    have ew := huniq _ ha'
    subst w'
    exact hs v w.val (fun hh => hne (Subtype.ext hh)) g f hgv hi' hu hf
  · rcases hh with heq|hp
    · exact hbd heq.symm
    · exact hp.1 rfl
  · rcases hh with heq|hp
    · exact hbe heq.symm
    · exact hp.2.1 rfl

end Gap.Adaptive.Obstruction
