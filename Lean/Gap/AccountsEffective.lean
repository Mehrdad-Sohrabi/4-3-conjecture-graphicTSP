import Gap.AccountsBudget

/-! # Activating a degree-two source through a child link -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem Links.Tree

lemma climb (w u : C.Piece) (hw : H.plan.tree.Below k w) (hne : w ≠ k)
    (hu : H.plan.tree.Below w u) : H.Apart k u w := by
  by_cases hh : u = w
  · subst u; exact fun _ _ => Iff.rfl
  have hn : u ≠ k := fun he => hne ((he ▸ hu : H.plan.tree.Below w k).antisymm hw)
  have hr : u ≠ H.plan.tree.root := by
    rintro rfl
    exact hh hu.at_root.symm
  have hp : H.plan.tree.parent u ≠ k :=
    fun he => hne ((he ▸ hu.parent hh : H.plan.tree.Below w k).antisymm hw)
  exact fun Q hQ => (hQ (.inl ⟨u,hr⟩) hn hp).trans (climb w _ hw hne (hu.parent hh) Q hQ)
termination_by H.plan.tree.depth u
decreasing_by exact H.plan.tree.down u hr

lemma external {v j : V} (hv : C.owner v = k) (hne : v ≠ H.plan.lower k)
    (hj : j ≠ v) (hout : C.owner j ∉ H.plan.tree.shore H.plan.upper k (.site v)) :
    ∃ i ∈ fiber k, i ≠ v ∧ Outside (a H.links) (b H.links) v j i := by
  by_cases he : C.owner j = k
  · exact ⟨j,mem_fiber.mpr he,hj,fun _ _ => Iff.rfl⟩
  by_cases ht : H.plan.tree.Below k (C.owner j)
  · obtain ⟨w,hw,hw',hwu⟩ := ht.branch he
    have h₁ : H.plan.upper w ≠ v := fun hh => hout ⟨w,hw,hw',hh,hwu⟩
    have h₂ : H.plan.lower w ≠ v := fun hh =>
      hw ((H.plan.lo w).symm.trans ((congrArg C.owner hh).trans hv))
    have h₃ : w ≠ H.plan.tree.root := by
      intro hh; rw [hh,H.plan.tree.fixed] at hw'; exact hw (hh.trans hw')
    have h := H.climb k w _ (hw' ▸ H.plan.tree.parent_step w) hw hwu
    exact ⟨H.plan.upper w,mem_fiber.mpr ((H.plan.hi w).trans hw'),h₁,fun S hS =>
      (h.physical hv rfl (H.plan.lo w) he hw S hS).trans (hS (.inr (.inl ⟨w,h₃⟩)) h₂ h₁)⟩
  have hr : k ≠ H.plan.tree.root := by
    rintro rfl
    exact ht (H.plan.tree.below_root _)
  have hp : ¬H.plan.tree.Below k (H.plan.tree.parent k) :=
    fun h => (H.plan.tree.down k hr).not_ge h.depth
  have hp' : H.plan.tree.parent k ≠ k := fun hh => hp ⟨0,hh⟩
  have h₁ : H.plan.upper k ≠ v := fun hh =>
    hp' ((H.plan.hi k).symm.trans ((congrArg C.owner hh).trans hv))
  have h : H.Apart k (C.owner j) (H.plan.tree.parent k) :=
    fun Q hQ => (H.up k _ ht Q hQ).trans (H.up k _ hp Q hQ).symm
  exact ⟨H.plan.lower k,mem_fiber.mpr (H.plan.lo k),hne.symm,fun S hS =>
    (h.physical hv rfl (H.plan.hi k) he hp' S hS).trans
      (hS (.inr (.inl ⟨k,hr⟩)) hne.symm h₁).symm⟩

lemma at_child (hk : ¬ Contraction.Plain k)
    {w : C.Piece} (hw : w ≠ k) (hp : H.plan.tree.parent w = k)
    (hne : H.plan.upper w ≠ H.plan.lower k)
    (hd : (H.inn k (H.plan.upper w)).card = 2) : H.Effective k (H.plan.upper w) := by
  let v := H.plan.upper w
  have hv : C.owner v = k := (H.plan.hi w).trans hp
  obtain ⟨e,x,y,he,hx,hy,hy'⟩ := H.active_site k w hk hw hp
  obtain ⟨q,hq,hq',hqv,hqx⟩ := hx
  have h₁ : H.plan.tree.Below k q := hq' ▸ H.plan.tree.parent_step q
  have h₂ : C.owner x ≠ k := fun hh => hq ((hh ▸ hqx : H.plan.tree.Below q k).antisymm h₁)
  have h₃ : q ≠ H.plan.tree.root := by
    intro hh; rw [hh,H.plan.tree.fixed] at hq'; exact hq (hh.trans hq')
  have ho := (H.climb k q _ h₁ hq hqx).physical hv rfl (H.plan.lo q) h₂ hq
  have hxv : x ≠ v := fun hh => h₂ ((congrArg C.owner hh).trans hv)
  obtain ⟨z,hz,hz',ho'⟩ := H.external k hv hne hy' hy
  have hxy : Outside (a H.links) (b H.links) v x y := by
    intro S hS
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hS (.inr (.inr e)) hxv hy'
    · exact (hS (.inr (.inr e)) hy' hxv).symm
  obtain ⟨d,hd'⟩ := card_pos.mp (show 0 < (H.inn k v).card by rw [hd]; decide)
  obtain ⟨hi,ha,hb⟩ := mem_filter.mp hd'
  have hadj := Plan.host H.links C.packing_host d
  have touch : ∃ i ∈ fiber k, i ≠ v ∧ Touch (a H.links) (b H.links) v d i := by
    rcases (mem_filter.mp hi).2 with ha'|hb'
    · exact ⟨_,hb,ha' ▸ hadj.ne.symm,.inl ⟨ha',rfl⟩⟩
    · exact ⟨_,ha,hb' ▸ hadj.ne,.inr ⟨hb',rfl⟩⟩
  obtain ⟨i,hi,hi',ht⟩ := touch
  have hf : Flip (a H.links) (b H.links) (a H.links) (b H.links) (fiber k) :=
    fun _ => .inl ⟨rfl,rfl⟩
  have h₄ := hf.bypass (H.member k hk) v (mem_fiber.mpr hv) i hi z hz hi' hz'
  refine ⟨hd,d,.inr (.inl ⟨q,h₃⟩),i,H.plan.lower q,decide_eq_true hd',decide_eq_false ?_,
    ht,.inr ⟨hqv,rfl⟩,?_⟩
  · intro h
    exact hq ((H.plan.lo q).symm.trans (mem_fiber.mp (mem_filter.mp h).2.1))
  intro S hS
  exact (h₄ S hS).trans ((ho' S hS).symm.trans ((hxy S hS).symm.trans (ho S hS)))

end
end Gap.Cover.Augmentation
