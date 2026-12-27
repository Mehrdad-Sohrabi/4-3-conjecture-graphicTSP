import Gap.LinksStar
import Gap.Parity

/-!
# Preserving bridgelessness when expanding virtual stars

A retained connected core spans the original tree vertices. The remaining
links are replaced by attaching trees. An edge cut separating original
vertices lifts a second crossing from the unexpanded graph. For a cut
isolating only new vertices, a shallowest new vertex has a parent outside
and a deepest has a child outside. This proves the hypotheses needed by
the parity theorem for the expanded labelled multigraph.
-/

namespace Gap.Links.Expansion

open Finset Labelled
open scoped Classical
noncomputable section

variable {V E F J Z I : Type} {a b : E → V} {u v : F → V}
  {c d : J → V ⊕ Z}

/-- An attaching tree is directed toward its exit, has no interior
leaves, and each of its original participants has one attaching edge.
The auxiliary virtual links may be oriented in either direction. -/
structure Attached (u v : F → V) (c d : J → V ⊕ Z) (exit : I → V)
    (owner : Z → I) (star : F → I) (depth : Z → ℕ) : Prop where
  up : ∀ z, ∃ e, c e = .inr z ∧
    (d e = .inl (exit (owner z)) ∨
      ∃ w, d e = .inr w ∧ owner w = owner z ∧ depth w < depth z)
  down : ∀ z, ∃ e, d e = .inr z ∧
    ((∃ p, c e = .inl p) ∨ ∃ w, c e = .inr w ∧ depth z < depth w)
  tails : ∀ f, ∃ z, owner z = star f ∧ ∃ e, c e = .inl (u f) ∧ d e = .inr z
  heads : ∀ f, v f = exit (star f) ∨ ∃ g, star g = star f ∧ u g = v f

variable {exit : I → V} {owner : Z → I} {star : F → I} {depth : Z → ℕ}

lemma Attached.lift (h : Attached u v c d exit owner star depth) (P : V ⊕ Z → Prop)
    (hs : ∀ e, P (c e) ↔ P (d e)) (f : F) : P (.inl (u f)) ↔ P (.inl (v f)) := by
  have hpath (z : Z) : P (.inr z) ↔ P (.inl (exit (owner z))) := by
    induction z using WellFounded.induction (measure depth).wf with
    | h z ih =>
      obtain ⟨e,he,h'⟩ := h.up z
      have hg := hs e
      rw [he] at hg
      rcases h' with hd | ⟨w,hd,hw,hlt⟩
      · rwa [hd] at hg
      · rw [hd] at hg
        exact hg.trans (hw ▸ ih w hlt)
  have ht (g : F) : P (.inl (u g)) ↔ P (.inl (exit (star g))) := by
    obtain ⟨z,hz,e,hc,hd⟩ := h.tails g
    have hg := hs e
    rw [hc,hd] at hg
    exact hg.trans (hz ▸ hpath z)
  rcases h.heads f with he | ⟨g,hg,he⟩
  · rw [he]; exact ht f
  · have hg' := ht g
    rw [hg,he] at hg'
    exact (ht f).trans hg'.symm

lemma tree_core (B : Tree V) (h : ∀ v, v ≠ B.root → ∃ e, a e = v ∧ b e = B.parent v)
    (P : V → Prop) (he : ∀ e, P (a e) ↔ P (b e)) : ∀ i j, P i ↔ P j := by
  have hp (i) : P i ↔ P B.root := by
    induction i using WellFounded.induction (measure B.depth).wf with
    | h i ih =>
      by_cases hi : i = B.root
      · rw [hi]
      obtain ⟨e,ha,hb⟩ := h i hi
      have h' := he e
      rw [ha,hb] at h'
      exact h'.trans (ih _ (B.down i hi))
  exact fun i j => (hp i).trans (hp j).symm

def expand (a : E → V) (c : J → V ⊕ Z) : E ⊕ J → V ⊕ Z :=
  Sum.elim (fun e => Sum.inl (a e)) c

theorem Attached.noBridge [Fintype V] [Fintype Z]
    (h : Attached u v c d exit owner star depth)
    (hcore : ∀ P : V → Prop, (∀ e, P (a e) ↔ P (b e)) → ∀ i j, P i ↔ P j)
    (hb : Labelled.noBridge (Sum.elim a u) (Sum.elim b v)) :
    Labelled.noBridge (expand a c) (expand b d) := by
  intro S e hs ht
  by_contra hn
  have same (j : E ⊕ J) (hje : j ≠ e) : expand a c j ∈ S ↔ expand b d j ∈ S := by
    by_contra hi
    exact hn ⟨j,hje,by tauto⟩
  cases e with
  | inl e =>
    let T := univ.filter fun i : V => (Sum.inl i : V ⊕ Z) ∈ S
    have hm (i : V) : i ∈ T ↔ Sum.inl i ∈ S := by simp [T]
    obtain ⟨j,hne,hcut⟩ := hb T (.inl e) ((hm _).mpr hs) (mt (hm _).mp ht)
    cases j with
    | inl j =>
      change a j ∈ T ↔ b j ∉ T at hcut
      rw [hm,hm] at hcut
      have hsame : Sum.inl (a j) ∈ S ↔ Sum.inl (b j) ∈ S :=
        same (.inl j) (by simpa using hne)
      tauto
    | inr j =>
      change u j ∈ T ↔ v j ∉ T at hcut
      rw [hm,hm] at hcut
      have hsame := h.lift (fun y => y ∈ S) (fun e => same (.inr e) (by simp)) j
      tauto
  | inr e =>
    change c e ∈ S at hs
    change d e ∉ S at ht
    have hold := hcore (fun i => Sum.inl i ∈ S) (fun j => same (.inl j) (by simp))
    have back (j : J) (hj : d j ∈ S) (hj' : c j ∉ S) : False := by
      have hne : j ≠ e := by intro hje; subst j; exact hj' hs
      exact hj' ((same (.inr j) (by simp [hne])).mpr hj)
    by_cases hall : ∀ i : V, Sum.inl i ∈ S
    · let T := univ.filter fun z : Z => (Sum.inr z : V ⊕ Z) ∉ S
      have hm (i : Z) : i ∈ T ↔ Sum.inr i ∉ S := by simp [T]
      have hne : T.Nonempty := by
        cases he : d e with
        | inl i => exact (ht (he ▸ hall i)).elim
        | inr z => exact ⟨z,(hm z).mpr (he ▸ ht)⟩
      obtain ⟨z,hz,hmin⟩ := exists_min_image T depth hne
      obtain ⟨j,hc,hd⟩ := h.up z
      refine back j ?_ (hc.symm ▸ (hm z).mp hz)
      rcases hd with hd | ⟨w,hd,_,hw⟩
      · rw [hd]; exact hall _
      · rw [hd]
        by_contra h'
        exact hw.not_ge (hmin w ((hm w).mpr h'))
    · push Not at hall
      obtain ⟨i,hi⟩ := hall
      have hout (j : V) : Sum.inl j ∉ S := fun hj => hi ((hold j i).mp hj)
      let T := univ.filter fun z : Z => (Sum.inr z : V ⊕ Z) ∈ S
      have hm (i : Z) : i ∈ T ↔ Sum.inr i ∈ S := by simp [T]
      have hne : T.Nonempty := by
        cases he : c e with
        | inl i => exact (hout i (he ▸ hs)).elim
        | inr z => exact ⟨z,(hm z).mpr (he ▸ hs)⟩
      obtain ⟨z,hz,hmax⟩ := exists_max_image T depth hne
      obtain ⟨j,hd,hc⟩ := h.down z
      refine back j (hd.symm ▸ (hm z).mp hz) ?_
      rcases hc with ⟨p,hp⟩ | ⟨w,hw,hlt⟩
      · rw [hp]; exact hout _
      · rw [hw]
        exact fun h' => hlt.not_ge (hmax w ((hm w).mpr h'))

end
end Gap.Links.Expansion
