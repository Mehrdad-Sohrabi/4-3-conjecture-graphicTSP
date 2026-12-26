import Gap.EarGuardSupply

/-! # A bypass for every tested child group -/
noncomputable section
namespace Gap.Links.Choice
open Finset
open scoped Classical
variable {V E U J R K : Type} {B : Tree V} {L : Ends V E}
  {base : R → V} {kind : R → Kind K} {site : V → K} {d : V}
  (C : Choice (B.tests site (B.mark site L) base kind) L)

lemma site_cross {u : V} {c : K} {r : R} (hr : base r = u) (hk : kind r = .site c) :
    ∃ e : ↥C.chosen, ∃ x y,
      ((C.tail e = x ∧ C.head e = y) ∨ (C.head e = x ∧ C.tail e = y)) ∧
        x ∈ B.shore site u (.site c) ∧ y ∉ B.shore site u (.site c) ∧ y ≠ u := by
  obtain ⟨e,he⟩ := C.covers_test r
  have entry {x y} (hj : L.joins e.val x y)
      (hin : x ∈ (B.tests site (B.mark site L) base kind).lower r)
      (ho : (B.tests site (B.mark site L) base kind).out r e.val y) :
      x ∈ B.shore site u (.site c) ∧ y ∉ B.shore site u (.site c) ∧ y ≠ u := by
    change x ∈ B.shore site (base r) (kind r) at hin
    change B.away site (B.mark site L) (base r) (kind r) e.val y at ho
    rw [hr,hk] at hin ho
    refine ⟨hin,ho.1,?_⟩
    rintro rfl
    exact ho.2 rfl (Tree.marked hj hin)
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨e,_,_,.inl ⟨rfl,rfl⟩,entry (C.joins e) h₁ h₂⟩
  exact ⟨e,_,_,.inr ⟨rfl,rfl⟩,entry (C.joins e).symm h₁ h₂⟩

lemma guard (hc : ∀ u c, B.Duties site d u (.site c) →
      ∃ r, base r = u ∧ kind r = .site c) {p : V → U} {a b : J → U}
    (ht : ∀ k, ∀ c : U → Prop, (∀ e, a e ≠ p k → b e ≠ p k → (c (a e) ↔ c (b e))) →
      ∀ u, u ≠ B.root → u ≠ k → B.parent u ≠ k → (c (p u) ↔ c (p (B.parent u))))
    (hl : ∀ k, ∀ c : U → Prop, (∀ e, a e ≠ p k → b e ≠ p k → (c (a e) ↔ c (b e))) →
      ∀ e, C.tail e ≠ k → C.head e ≠ k → (c (p (C.tail e)) ↔ c (p (C.head e)))) :
    B.Guard site d p a b := by
  intro k s hh
  obtain ⟨r,hr,hk⟩ := hc _ _ hh
  obtain ⟨e,x,y,he,hx,hy,hy'⟩ := C.site_cross hr hk
  have hx' := Tree.below_site hx
  obtain ⟨w,hw,hp,hv,hb⟩ := hx
  have ends : ∃ z, ((k ≠ B.root ∧ z = B.parent k) ∨
      (z ≠ k ∧ B.parent z = k ∧ site z ≠ s)) ∧
      ((¬B.Below k y ∧ z = B.parent k ∧ k ≠ B.root) ∨ (B.Below z y ∧ B.Below k z ∧ z ≠ k)) := by
    by_cases hm : B.Below k y
    · obtain ⟨j,hj,hj',h⟩ := hm.branch hy'
      exact ⟨j,.inr ⟨hj,hj',fun hv => hy ⟨j,hj,hj',hv,h⟩⟩,.inr ⟨h,hj' ▸ B.parent_step j,hj⟩⟩
    have hn : k ≠ B.root := fun h => hm (h.symm ▸ B.below_root y)
    exact ⟨_,.inl ⟨hn,rfl⟩,.inl ⟨hm,rfl,hn⟩⟩
  obtain ⟨z,hz,h⟩ := ends
  refine ⟨w,⟨hw,hp,hv⟩,z,hz,?_⟩
  intro c hcc
  have htree := ht k c hcc
  have up (u : V) (hu : ¬B.Below k u) : c (p u) ↔ c (p B.root) := by
    induction u using WellFounded.induction (measure B.depth).wf with
    | h u ih =>
      by_cases hr : u = B.root
      · rw [hr]
      have hp : ¬ B.Below k (B.parent u) := fun hh => hu (hh.trans (B.parent_step _))
      exact (htree u hr (fun he => hu ⟨0,he⟩) (fun he => hp ⟨0,he⟩)).trans (ih _ (B.down _ hr) hp)
  have below (w : V) (hw : w ≠ k) (hk : B.Below k w) (u : V) (hu : B.Below w u) :
      c (p u) ↔ c (p w) := by
    have hkw : ¬B.Below w k := fun h => hw (h.antisymm hk)
    have hwr : w ≠ B.root := fun h => hw (h.trans (h ▸ hk : B.Below k B.root).at_root.symm)
    induction u using WellFounded.induction (measure B.depth).wf with
    | h u ih =>
      by_cases he : u = w
      · rw [he]
      have hr : u ≠ B.root := fun h => hwr (h ▸ hu : B.Below w B.root).at_root
      have hp := hu.parent he
      exact (htree u hr (fun h => hkw (h ▸ hu)) (fun h => hkw (h ▸ hp))).trans (ih _ (B.down _ hr) hp)
  have ey : c (p y) ↔ c (p z) := by
    rcases h with ⟨hn,rfl,hr⟩|⟨h₁,h₂,h₃⟩
    · exact (up _ hn).trans (up _ (fun h => (B.down k hr).not_ge h.depth)).symm
    exact below z h₃ h₂ y h₁
  refine (below w hw (hp ▸ B.parent_step w) x hb).symm.trans (Iff.trans ?_ ey)
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hl k c hcc e hx' hy'
  exact (hl k c hcc e hy' hx').symm

end Gap.Links.Choice
