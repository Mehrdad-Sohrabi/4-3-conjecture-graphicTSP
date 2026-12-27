import Gap.AdaptiveRank

/-! # Constructing the turns from the induced cycle cuts -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP GraphicTSP.Matching Shortcut Obstruction
open scoped Classical
variable {J : MGraph} {S T : Finset ℕ} {z c v : ℕ} {b f : J.Edge}

structure Marked (J : MGraph) (S : Finset ℕ) (vertex : ℕ) extends Turn J where
  at_vertex : toTurn.v = vertex
  boundary : Crosses J S.toList toTurn.spare

namespace Marked

lemma prescribed (h : Primitive J) (hv : v ∈ J.verts) (hi : J.Incident b v)
    (hb : Crosses J S.toList b) : ∃ m : Marked J S v, m.spare = b := by
  obtain ⟨a,d,had,hab,hdb,he⟩ := remaining h hv hi
  exact ⟨⟨⟨v,hv,a,d,b,had,hab,hdb,fun e => by rw [he];tauto⟩,rfl,hb⟩,rfl⟩

lemma exists_of_mem (h : Primitive J) (H : InducedRim J S) (hv : v ∈ S) :
    Nonempty (Marked J S v) := by
  obtain ⟨f,hf,hi⟩ := H.spare h hv
  exact ⟨(prescribed h (H.verts h.wf _ hv) hi hf).choose⟩

variable (m : Marked J S v)

lemma labels (f : J.Edge) : J.Incident f v ↔ f = m.left ∨ f = m.right ∨ f = m.spare :=
  (iff_of_eq (congrArg (J.Incident f) m.at_vertex.symm)).trans (m.incident f)

lemma off : m.spare ∉ internalLabels J S := InducedRim.outside m.boundary
lemma at_spare : J.Incident m.spare v := (m.labels _).mpr (.inr (.inr rfl))

lemma pair (H : InducedRim J S) (hv : v ∈ S) :
    (internalLabels J S).filter (fun i => J.Incident i v) = {m.left,m.right} := by
  have hcard : degree (internalLabels J S) v = 2 := (degree_eq _ v).trans (H v hv)
  refine eq_of_subset_of_card_le ?_ (by rw [card_pair m.lr];exact hcard.ge)
  intro f hf
  obtain ⟨hmem,hi⟩ := mem_filter.mp hf
  have hn : f ≠ m.spare := ne_of_mem_of_not_mem hmem m.off
  simp only [m.labels] at hi
  simp only [mem_insert,mem_singleton]
  tauto

lemma cycle (H : InducedRim J S) (hv : v ∈ S) (i : J.Edge) :
    i ∈ internalLabels J S ∧ J.Incident i v ↔ i = m.left ∨ i = m.right := by
  have eq := (mem_filter (s := internalLabels J S) (p := fun e => J.Incident e v) (a := i))
  rw [m.pair H hv,mem_insert,mem_singleton] at eq
  exact eq.symm

lemma unique (H : InducedRim J S) (hv : v ∈ S) (hf : Crosses J S.toList f)
    (hi : J.Incident f v) : m.spare = f := by
  have h := InducedRim.outside hf
  have hh := m.cycle H hv f
  have he := (m.labels _).mp hi
  grind

lemma covers {X : Type} (h : Primitive J) (H : InducedRim J S) (hb : Joins b z c)
    (hz : z ∈ S) (hc : c ∉ S) (pos : X → ℕ)
    (all : ∀ v ∈ S, v ≠ z → ∃ x, pos x = v) (m : ∀ x, Marked J S (pos x)) :
    CoversSpares (fun x => (m x).toTurn) b S := by
  intro f hf hne
  have hit : ∃ v ∈ S, J.Incident f v := by
    simp only [Crosses,mem_toList] at hf
    by_cases h₀ : (J.ends f).1 ∈ S
    · exact ⟨_,h₀,Or.inl rfl⟩
    exact ⟨_,by_contra (fun hn => h₀ (hf.mpr hn)),Or.inr rfl⟩
  obtain ⟨v,hv,hi⟩ := hit
  have hn : v ≠ z := by
    rintro rfl
    obtain ⟨d,hd⟩ := prescribed h (H.verts h.wf _ hv)
      ((incident_ends hb _).mpr (.inl rfl)) (InducedRim.cross hb hv hc)
    exact hne ((d.unique H hv hf hi).symm.trans hd)
  obtain ⟨x,rfl⟩ := all v hv hn
  exact ⟨x,(m x).unique H hv hf hi⟩

end Marked

structure Choices (J : MGraph) (z c : ℕ) (S T : Finset ℕ) where
  C : ∀ x : Meet S z, Marked J S x.val
  D : ∀ y : Fork T c, Marked J T y.val

namespace Zones
variable (A : Zones J b z c S T)
include A

lemma choices : Nonempty (Choices J z c S T) := by
  have dst (y : Fork T c) : Nonempty (Marked J T y.val) := by
    rcases A.finish with h|h
    · exact Marked.exists_of_mem A.kernel h.induced y.property.1
    have he : y.val = c := mem_singleton.mp (h ▸ y.property.1)
    have hf : Crosses J T.toList b := InducedRim.cross (Or.symm A.port) A.dst_mem A.s_out
    have hi : J.Incident b y.val := (incident_ends A.port _).mpr (.inr he)
    exact ⟨(Marked.prescribed A.kernel (A.dst_vert y.property.1) hi hf).choose⟩
  exact ⟨⟨fun x => Classical.choice (Marked.exists_of_mem A.kernel A.start.induced
    (mem_erase.mp x.property).2),fun y => Classical.choice (dst y)⟩⟩

lemma cover_src (K : Choices J z c S T) :
    CoversSpares (fun x => (K.C x).toTurn) b S :=
  Marked.covers A.kernel A.start.induced A.port A.src_mem A.t_out
    (fun x : Meet S z => x.val) (fun _ hv hn => ⟨⟨_,mem_erase.mpr ⟨hn,hv⟩⟩,rfl⟩) K.C

lemma cover_dst (K : Choices J z c S T) (H : InducedRim J T) :
    CoversSpares (fun y => (K.D y).toTurn) b T :=
  Marked.covers A.kernel H (Or.symm A.port) A.dst_mem A.s_out
    (fun y : Fork T c => y.val) (fun _ hv hn => ⟨⟨_,hv,Or.inl hn⟩,rfl⟩) K.D

end Zones
end Gap.Adaptive.Peripheral
