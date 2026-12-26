import Gap.EarMultiShore

/-! # Realizing virtual labels when parallel tree links are permitted -/
noncomputable section
namespace Gap.Links.Pieces.Bundle
open Finset Labelled Expansion
open scoped Classical
variable {V W I K R : Type} {G : SimpleGraph W} {B : Tree V}
  {par : W → W → Prop} {D : Pieces G V I K} {H : D.Bundle B par}

variable {T : Tests V H.Label R} (C : Choice T H.ends)

def real (e : ↥C.chosen) : Prop := ∃ p, e.val = .inl p

private lemma virtual_exists (e : C.Virtual (real C)) : ∃ p, e.val.val = .inr p := by
  cases h : e.val.val with
  | inl p => exact (e.property ⟨p,h⟩).elim
  | inr p => exact ⟨p,rfl⟩

def starLabel (e : C.Virtual (real C)) : H.Virtual := (virtual_exists C e).choose

private lemma end_order (e : C.Virtual (real C)) :
    ((starLabel C e).val.2.1 = C.tail e.val ∧ H.hub (starLabel C e).val.1 = C.head e.val) ∨
    ((starLabel C e).val.2.1 = C.head e.val ∧ H.hub (starLabel C e).val.1 = C.tail e.val) := by
  have hj := C.joins e.val
  rw [(virtual_exists C e).choose_spec] at hj
  exact hj

def stars : C.Stars (real C) I where
  index e := (starLabel C e).val.1
  hub := H.hub
  incident e := by
    rcases end_order C e with h | h
    · exact .inr h.2.symm
    · exact .inl h.2.symm

lemma real_adj (e : C.RealLink (real C)) :
    G.Adj (D.pos (C.tail e.val)) (D.pos (C.head e.val)) := by
  obtain ⟨p,hp⟩ := e.property
  have hj := C.joins e.val
  rw [hp] at hj
  change (p.val.1 = C.tail e.val ∧ p.val.2 = C.head e.val) ∨
    (p.val.1 = C.head e.val ∧ p.val.2 = C.tail e.val) at hj
  rcases hj with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [← h1,← h2]; exact p.property.1
  · rw [← h1,← h2]; exact p.property.1.symm

/-- Use the actual attachment already specified by the virtual label,
with the same attachment whenever the hub is used. -/
lemma incidence (e : C.Virtual (real C)) (v : V) (hv : C.tail e.val = v ∨ C.head e.val = v) :
    ∃ z : D.Interior, z.fst = (stars C).index e ∧ G.Adj (D.pos v) z.snd.val ∧
      H.atEnd e.val.val v = D.port (D.pos v) z.snd.val := by
  have hj := end_order C e
  have h : v = (starLabel C e).val.2.1 ∨ v = H.hub (starLabel C e).val.1 := by grind
  have he : e.val.val = .inr (starLabel C e) := (virtual_exists C e).choose_spec
  rcases h with rfl | rfl
  · exact ⟨⟨_,(starLabel C e).val.2.2,(starLabel C e).property.1⟩,rfl,(starLabel C e).property.2.1,
      by rw [he]; simp [Bundle.atEnd]⟩
  · exact ⟨⟨_,_,H.inside (starLabel C e).val.1⟩,rfl,H.attached _,
      by rw [he]; exact H.fixed_hub _⟩

lemma exit_point {exit : I → V}
    (hx : ∀ i, C.Exit ((stars C).part i) ((stars C).hub i) (exit i)) (i : I) :
    ∃ z : D.Interior, z.fst = i ∧ G.Adj (D.pos (exit i)) z.snd.val := by
  rcases (hx i).chosen with he | ⟨e,he,_,h'⟩
  · exact ⟨⟨_,_,H.inside i⟩,rfl,by rw [he]; exact H.attached i⟩
  obtain ⟨h,he⟩ := (mem_filter.mp he).2
  obtain ⟨z,hz,hp,_⟩ := incidence C ⟨e,h⟩ _ (.inr h')
  exact ⟨z,hz.trans he,hp⟩

lemma parallel_pair (d : C.RealLink (real C))
    (he : B.parent (C.tail d.val) = C.head d.val) :
    par (D.pos (C.tail d.val)) (D.pos (C.head d.val)) := by
  obtain ⟨p,hp⟩ := d.property
  have hj := C.joins d.val
  rw [hp] at hj
  change (p.val.1 = C.tail d.val ∧ p.val.2 = C.head d.val) ∨
    (p.val.1 = C.head d.val ∧ p.val.2 = C.tail d.val) at hj
  rcases hj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [← h₁,← h₂] at he ⊢
    exact p.property.2.1 he
  rw [← h₁,← h₂] at he ⊢
  exact p.property.2.2 he

end Gap.Links.Pieces.Bundle
