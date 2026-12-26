import Gap.EarPruned

/-! # The selected internal test gives a bypass at every nonleaf -/
noncomputable section
namespace Gap.Links
open Finset
open scoped Classical
variable {V E U J R K : Type} {B : Tree V} {L : Ends V E}
  {base : R → V} {kind : R → Kind K} {site : V → K} {atEnd : E → V → K}

def Tree.Bypass (B : Tree V) (p : V → U) (a b : J → U) :=
  ∀ k, k ≠ B.root → B.hasChild k →
  ∃ w, w ≠ k ∧ B.parent w = k ∧
    ∀ c : U → Prop, (∀ e, a e ≠ p k → b e ≠ p k → (c (a e) ↔ c (b e))) →
      (c (p (B.parent k)) ↔ c (p w))

namespace Choice
variable (C : Choice (B.tests site atEnd base kind) L)

lemma internal_cross (hc : B.complete base kind) {k : V} (hn : k ≠ B.root) (ht : B.hasChild k) :
    ∃ e : ↥C.chosen, ∃ x y,
      ((C.tail e = x ∧ C.head e = y) ∨ (C.head e = x ∧ C.tail e = y)) ∧
        B.Below k x ∧ x ≠ k ∧ ¬ B.Below k y := by
  obtain ⟨r,hr,hk⟩ := hc k hn
  rw [ite_eq_left ht] at hk
  obtain ⟨e,he⟩ := C.covers_test r
  have hin (w : V) (h : w ∈ (B.tests site atEnd base kind).lower r) : B.Below k w ∧ w ≠ k := by
    change w ∈ B.shore site (base r) (kind r) at h
    rw [hr,hk] at h
    exact h
  have hout (w : V) (ho : (B.tests site atEnd base kind).out r e.val w) :
      ¬ B.Below k w := by
    change B.away site atEnd (base r) (kind r) e.val w at ho
    rw [hr,hk] at ho
    exact fun h => ho.1 ⟨h,ho.2⟩
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨e,_,_,.inl ⟨rfl,rfl⟩,(hin _ h₁).1,(hin _ h₁).2,hout _ h₂⟩
  exact ⟨e,_,_,.inr ⟨rfl,rfl⟩,(hin _ h₁).1,(hin _ h₁).2,hout _ h₂⟩

lemma bypass (hc : B.complete base kind) {p : V → U} {a b : J → U}
    (ht : ∀ k, ∀ c : U → Prop, (∀ e, a e ≠ p k → b e ≠ p k → (c (a e) ↔ c (b e))) →
      ∀ u, u ≠ B.root → u ≠ k → B.parent u ≠ k → (c (p u) ↔ c (p (B.parent u))))
    (hl : ∀ k, ∀ c : U → Prop, (∀ e, a e ≠ p k → b e ≠ p k → (c (a e) ↔ c (b e))) →
      ∀ e, C.tail e ≠ k → C.head e ≠ k → (c (p (C.tail e)) ↔ c (p (C.head e)))) :
    B.Bypass p a b := by
  intro k hn hh
  obtain ⟨e,x,y,he,hx,hx',hy⟩ := C.internal_cross hc hn hh
  obtain ⟨w,hw,hp,hb⟩ := hx.branch hx'
  have hwr : w ≠ B.root := by
    intro h
    rw [h,B.fixed] at hp
    exact hn hp.symm
  have hkw : ¬ B.Below w k := fun h =>
    (B.down w hwr).not_ge (hp.symm ▸ h.depth)
  refine ⟨w,hw,hp,?_⟩
  intro c h
  have hc := ht k c h
  have up (u : V) (hu : ¬B.Below k u) : c (p u) ↔ c (p B.root) := by
    induction u using WellFounded.induction (measure B.depth).wf with
    | h u ih =>
      by_cases hr : u = B.root
      · rw [hr]
      have hp : ¬ B.Below k (B.parent u) := fun hh => hu (hh.trans (B.parent_step _))
      exact (hc u hr (fun he => hu ⟨0,he⟩) (fun he => hp ⟨0,he⟩)).trans (ih _ (B.down _ hr) hp)
  have below (u : V) (hu : B.Below w u) : c (p u) ↔ c (p w) := by
    induction u using WellFounded.induction (measure B.depth).wf with
    | h u ih =>
      by_cases he : u = w
      · rw [he]
      have hr : u ≠ B.root := fun h => hwr (h ▸ hu : B.Below w B.root).at_root
      have hp := hu.parent he
      exact (hc u hr (fun h => hkw (h ▸ hu)) (fun h => hkw (h ▸ hp))).trans (ih _ (B.down _ hr) hp)
  have hy' : y ≠ k := fun h => hy ⟨0,h⟩
  have hp' : ¬ B.Below k (B.parent k) := fun h => (B.down k hn).not_ge h.depth
  refine (up _ hp').trans ((up _ hy).symm.trans (Iff.trans ?_ (below _ hb)))
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hl k c h e hx' hy').symm
  exact hl k c h e hy' hx'

end Choice
end Gap.Links
