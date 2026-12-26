import Gap.AccountsMember

/-! # Lifting bypass paths to the physical labels -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem

def Apart (u w : C.Piece) := ∀ Q : C.Piece → Prop,
  (∀ e, src H.links e ≠ k → dst H.links e ≠ k →
    (Q (src H.links e) ↔ Q (dst H.links e))) → (Q u ↔ Q w)

variable {H k}
lemma Apart.physical {u w : C.Piece} (h : H.Apart k u w)
    {v i j : V} (hv : C.owner v = k) (hi : C.owner i = u) (hj : C.owner j = w)
    (hu : u ≠ k) (hw : w ≠ k) : Outside (a H.links) (b H.links) v i j := by
  intro S hs
  let Q (x : C.Piece) := H.plan.lower x ∈ S
  have eq {x y : V} (he : C.owner x = C.owner y) (hx : C.owner x ≠ k) : x ∈ S ↔ y ∈ S := by
    have hh := same.mp he
    clear he
    rw [SimpleGraph.reachable_iff_reflTransGen] at hh
    induction hh with
    | refl => rfl
    | @tail y z ht he ih =>
      have hy : C.owner y ≠ k := fun h => hx ((same.mpr
        (by rw [SimpleGraph.reachable_iff_reflTransGen]; exact ht)).trans h)
      have hy' : y ≠ v := by rintro rfl; exact hy hv
      have hz : z ≠ v := by rintro rfl; exact hy ((internal.mp he).2.trans hv)
      obtain ⟨e,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := kept H.links he.1
      · exact ih.trans (by simpa [h₁,h₂] using hs e (h₁.symm ▸ hy') (h₂.symm ▸ hz))
      · exact ih.trans (by simpa [h₁,h₂] using (hs e (h₁.symm ▸ hz) (h₂.symm ▸ hy')).symm)
  have lift {x : V} {m : C.Piece} (hx : C.owner x = m) (hn : m ≠ k) : x ∈ S ↔ Q m :=
    eq (hx.trans (H.plan.lo m).symm) (hx.symm ▸ hn)
  rw [lift hi hu,lift hj hw]
  apply h
  intro e h₁ h₂
  obtain ⟨_,ht,hf⟩ := physical_arc H.links e
  rw [← lift ht h₁,← lift hf h₂]
  exact hs (.inr e) (fun he => h₁ (ht.symm.trans ((congrArg C.owner he).trans hv)))
    (fun he => h₂ (hf.symm.trans ((congrArg C.owner he).trans hv)))

variable (H k)
lemma up (u : C.Piece) (h : ¬H.plan.tree.Below k u) :
    H.Apart k u H.plan.tree.root := by
  by_cases hr : u = H.plan.tree.root
  · subst u; exact fun _ _ => Iff.rfl
  have hp : ¬ H.plan.tree.Below k (H.plan.tree.parent u) :=
    fun hh => h (hh.trans (H.plan.tree.parent_step u))
  intro Q hQ
  exact (hQ (.inl ⟨u,hr⟩) (fun he => h ⟨0,he⟩) (fun he => hp ⟨0,he⟩)).trans
    (up _ hp Q hQ)
termination_by H.plan.tree.depth u
decreasing_by exact H.plan.tree.down u hr

lemma below (u : C.Piece) (h : H.plan.tree.Below k u) (hn : u ≠ k) :
    ∃ w, w ≠ k ∧ H.plan.tree.parent w = k ∧ H.Apart k u w := by
  have hr : u ≠ H.plan.tree.root := by
    rintro rfl
    exact hn h.at_root.symm
  by_cases hp : H.plan.tree.parent u = k
  · exact ⟨u,hn,hp,fun _ _ => Iff.rfl⟩
  obtain ⟨w,hw,hw',ha⟩ := below _ (h.parent hn) hp
  exact ⟨w,hw,hw',fun Q hQ => (hQ (.inl ⟨u,hr⟩) hn hp).trans (ha Q hQ)⟩
termination_by H.plan.tree.depth u
decreasing_by exact H.plan.tree.down u hr

lemma through_noncut (h : Noncut (graph C.packing G) k)
    (hn : k ≠ H.plan.tree.root) (hc : H.plan.tree.hasChild k) :
    ∃ w, w ≠ k ∧ H.plan.tree.parent w = k ∧ H.Apart k (H.plan.tree.parent k) w := by
  have hx : ∃ e : ↥H.links.chosen, ∃ x y,
      ((H.links.tail e = x ∧ H.links.head e = y) ∨
       (H.links.head e = x ∧ H.links.tail e = y)) ∧
       H.plan.tree.Below k x ∧ x ≠ k ∧ ¬ H.plan.tree.Below k y := by
    obtain ⟨e,hh⟩ := H.links.covers_test (.internal k hn hc h)
    rcases hh with ⟨hi,ho⟩|⟨hi,ho⟩
    · exact ⟨e,_,_,.inl ⟨rfl,rfl⟩,hi.1,hi.2,fun h => ho.1 ⟨h,ho.2⟩⟩
    · exact ⟨e,_,_,.inr ⟨rfl,rfl⟩,hi.1,hi.2,fun h => ho.1 ⟨h,ho.2⟩⟩
  obtain ⟨e,u,y,he,hu,hu',hy⟩ := hx
  obtain ⟨w,hw,hw',ha⟩ := H.below k u hu hu'
  have hp := H.up k (H.plan.tree.parent k) (fun he => (H.plan.tree.down k hn).not_ge he.depth)
  have hy' := H.up k y hy
  have hne : y ≠ k := fun h => hy ⟨0,h⟩
  refine ⟨w,hw,hw',?_⟩
  intro Q hQ
  apply (hp Q hQ).trans
  apply (hy' Q hQ).symm.trans
  apply Iff.trans _ (ha Q hQ)
  have h₁ := hQ (.inr e)
  change H.links.tail e ≠ k → H.links.head e ≠ k → (Q (H.links.tail e) ↔ Q (H.links.head e)) at h₁
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h₁ hu' hne).symm
  · exact h₁ hne hu'

lemma through (hg : TwoConnected G) (h : Contraction.Plain k)
    (hn : k ≠ H.plan.tree.root) (hc : H.plan.tree.hasChild k) :
    ∃ w, w ≠ k ∧ H.plan.tree.parent w = k ∧ H.Apart k (H.plan.tree.parent k) w :=
  H.through_noncut k (noncut hg h) hn hc

end
end Gap.Cover.Augmentation
