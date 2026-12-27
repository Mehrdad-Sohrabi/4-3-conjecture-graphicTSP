import Gap.AccountsEffective

/-! # Corners not covered by the two outgoing edges -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

lemma anchored_of_corner (hk : ¬Contraction.Plain k)
    (v : V) (hv : v ∈ fiber k) (hc : C.Corner v)
    (hd : (H.inn k v).card = 2) (hu : v ∉ C.designatedCorners k)
    (hne : v ≠ H.plan.lower k) (hp : H.port k v = ∅) :
    H.Anchored k := by
  rw [H.inner_card k v hv] at hd
  rcases C.designated hc hd with he|⟨j,he,ho⟩
  · exact (hu (mem_filter.mpr ⟨hv,hc,he⟩)).elim
  have hj : C.packing.Adj v j := Or.inl (by change j ∈ Slots.kept C.m v; simp [he])
  have hv' : C.owner v = k := mem_fiber.mp hv
  have : C.owner j ≠ k := fun h => ho (hv'.trans h.symm)
  rcases H.plan.retained hj ho with ⟨h,_⟩|⟨hl,hr⟩
  · exact (hne ((congrArg H.plan.lower hv'.symm).trans h).symm).elim
  have hw : H.plan.tree.parent (C.owner j) = k :=
    (H.plan.hi _).symm.trans ((congrArg C.owner hr).trans hv')
  refine ⟨v,hv,hne,hp,?_⟩
  change H.plan.upper (C.owner j) = v at hr
  rw [← hr]
  exact H.at_child k hk this hw (hr ▸ hne) (by rw [hr,H.inner_card k v hv,hd])

lemma omitted (hk : ¬Contraction.Plain k) (hn : ¬H.Anchored k)
    (hr : k ≠ H.plan.tree.root) :
    ((fiber k).filter (fun v => C.Corner v ∧ (H.inn k v).card = 2)) ⊆
      C.designatedCorners k ∪ (H.outs k).image (a H.links) := by
  intro v hv
  obtain ⟨hv,hc,hd⟩ := mem_filter.mp hv
  by_cases hu : v ∈ C.designatedCorners k
  · exact mem_union_left _ hu
  apply mem_union_right
  by_cases hp : H.port k v = ∅
  · have hne : v ≠ H.plan.lower k := by
      intro h
      rw [h] at hp
      exact hr ((H.at_lower k).mp hp)
    exact (hn (H.anchored_of_corner k hk v hv hc hd hu hne hp)).elim
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hp
  exact mem_image.mpr ⟨e,H.port_sub k hv he,(mem_filter.mp he).2.1⟩

end
end Gap.Cover.Augmentation
