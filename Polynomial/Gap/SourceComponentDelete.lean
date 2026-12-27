import Gap.SourceComponents

/-! Preserving the other connection while deleting one source edge. -/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {p c a x y : V} {C U Y S : Finset V} {eff : V → Prop}

def CanDelete (G : SimpleGraph V) (p a c x : V) (U : Finset V) : Prop :=
  (x ∈ U ∧ (neigh G x).card = 3 ∧ Slice (breakAt G c x) p a U) ∨
  (¬ Inner p a x ∧ 2 ≤ (neigh G x ∩ U).card)

namespace Slice

omit [Fintype V] [DecidableEq V] in
theorem keep (h : Slice G p a U) (hsub : H ≤ G)
    (he : ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → H.Adj i j) : Slice H p a U :=
  ⟨h.inside,fun i hi j hj e => h.closed i hi j hj (hsub e),
   fun P hP => h.connected P (fun i hi j hj e => hP i hi j hj (he i hi j hj e))⟩

theorem delete (h : Slice G p a U) (hg : Components G p a C eff)
    (hY : Slice G p a Y) (hn : Y.Nonempty) (hd : Disjoint U Y)
    (hc : c ∈ U) (h₃ : (neigh G c).card = 3)
    (hx : G.Adj c x) (he : CanDelete G p a c x U) :
    let H := breakAt G c x
    Slice H p a U ∧ TwoConnected H ∧ (neigh H c).card = 2 ∧ neigh H a \ U = neigh G a \ U := by
  let H := breakAt G c x
  have hsub : H ≤ G := break_le _ _ _
  have hcu := h.inside c hc
  have hcy : c ∉ Y := disjoint_left.mp hd hc
  have huv : Slice H p a U := by
    rcases he with ⟨_,_,he⟩|⟨hn,_⟩
    · exact he
    apply h.keep hsub
    intro i hi j hj hij
    exact ⟨hij,fun e => hn (e.2 ▸ h.inside _ hj),fun e => hn (e.1 ▸ h.inside _ hi)⟩
  have hyv : Slice H p a Y :=
    hY.keep hsub fun i hi j hj he =>
      ⟨he,fun e => hcy (e.1 ▸ hi),fun e => hcy (e.2 ▸ hj)⟩
  have htwo := Shore.nonseparable hg.base hg.cubic
  have one (i) (hi : ¬ Inner p a i) (ha : (neigh G i ∩ U).Nonempty)
      (hb : (neigh G i ∩ Y).Nonempty) :
      (neigh H i ∩ U).Nonempty ∧ (neigh H i ∩ Y).Nonempty := by
    have hic : i ≠ c := fun h => hi (h.symm ▸ hcu)
    have hex : ∃ j ∈ neigh G i ∩ U, i = x → j ≠ c := by
      by_cases hix : i = x
      · subst i
        have ht := (he.resolve_left (fun hh => hi (h.inside _ hh.1))).2
        obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp ht
        by_cases hjc : j = c
        · exact ⟨k,hk,fun _ => hjc ▸ hjk.symm⟩
        exact ⟨j,hj,fun _ => hjc⟩
      obtain ⟨j,hj⟩ := ha
      exact ⟨j,hj,fun eq => (hix eq).elim⟩
    obtain ⟨j,hj,hm⟩ := hex
    obtain ⟨k,hk⟩ := hb
    obtain ⟨hj,hju⟩ := mem_inter.mp hj
    obtain ⟨hk,hky⟩ := mem_inter.mp hk
    exact ⟨⟨j,mem_inter.mpr ⟨mem_neigh.mpr
      ⟨mem_neigh.mp hj,fun e => hic e.1,fun e => hm e.1 e.2⟩,hju⟩⟩,
      ⟨k,mem_inter.mpr ⟨mem_neigh.mpr
        ⟨mem_neigh.mp hk,fun e => hic e.1,fun e => hcy (e.2 ▸ hky)⟩,hky⟩⟩⟩
  obtain ⟨hp,hp'⟩ := one p (fun h => h.1 rfl) (h.attached htwo hg.ne ⟨c,hc⟩)
    (hY.attached htwo hg.ne hn)
  obtain ⟨ha,ha'⟩ := one a (fun h => h.2 rfl) (h.rev.attached htwo hg.ne.symm ⟨c,hc⟩)
    (hY.rev.attached htwo hg.ne.symm hn)
  have hin (hi : Inner p a x) := (he.resolve_right fun hh => hh.1 hi).2.1
  have hb := huv.restore hyv hd hp ha hp' ha' (after_cut hg.base hg.away hx h₃ hin)
  refine ⟨huv,Shore.nonseparable hb (Shore.down hg.cubic hsub),?_,?_⟩
  · rw [← Shore.singleton,ends hx (by rwa [Shore.singleton])]
  ext j
  rw [mem_sdiff,mem_sdiff,mem_neigh,mem_neigh]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,fun e => hcu.2 e.1.symm,fun e => h.2 (e.2.symm ▸ hc)⟩,h.2⟩⟩

end Slice
end Gap.Source
