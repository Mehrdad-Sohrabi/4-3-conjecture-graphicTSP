import Gap.EarSproutLeaf

/-! # The enlarged block minus any retained leaf is still connected -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation Layer
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {M : SimpleGraph V} {K D T U : Finset V} {f : V → V} {r i x o : V} {side : E → Bool}
  {A : V → Prop} {Q : V → E → Prop} [Fintype W] [Fintype J] {P : Layer.Plan L K D side A M r}
  {R : Rims L} {g h : V → ℕ} {F B : Finset E}
  {Y : Frame P W J} (Z : Extra Y R Q U F g) (hD : D ⊆ K)

include Z hD

variable [Fintype V]

lemma all_color (hk : Private (graph L) Tᶜ K) (hp : Prior L T B) (hb : F ⊆ B)
    (i : ↥D) (hi : P.B.Kept (need A) (node i))
    (hl : ¬ P.T.hasChild ⟨node i,hi⟩) (ho : o ∉ T) (c : V → Prop)
    (hc : ∀ a ∈ B, L.a a ≠ i.val → L.b a ≠ i.val → Same L c a)
    (v) (hv : v ≠ i.val) (hw : v ∈ U ∨ (v ∉ K ∧ ∃ y ∈ U, (graph L).Adj y v)) :
    c v ↔ c o := by
  have hii : i.val ∈ U := Z.grows ((Y.in_used i).mpr (Y.M.kept hi))
  rcases hw with hv' | ⟨hv',hh⟩
  case inr => exact old_color Z hD hk hp hb hii ho c hc _ hv' hh
  by_contra he
  let S := U.filter fun a => a ≠ i.val ∧ ¬ (c a ↔ c o)
  have hS : S.Nonempty := ⟨_,mem_filter.mpr ⟨hv',hv,he⟩⟩
  have prop (a) (ha : a ∈ S) (b) (hbi : b ≠ i.val) (e) (he : e ∈ F)
      (hj : L.joins e a b) : b ∈ S := by
    obtain ⟨ha,ha',ha''⟩ := mem_filter.mp ha
    have h₁ : c a ↔ c b := by
      apply (same_iff hj c).mp
      apply hc _ (hb he) <;> unfold Ends.joins at hj <;> grind
    have hn : ¬(c b ↔ c o) := fun h => ha'' (h₁.trans h)
    have hu : b ∈ U := by
      by_contra hh
      have hbk : b ∉ K := by
        obtain ⟨x,hx,y,hy,hj'⟩ := Z.within e he
        unfold Ends.joins at hj hj'
        grind
      exact hn (old_color Z hD hk hp hb hii ho c hc _ hbk
        ⟨_,ha,ne_of_mem_of_not_mem ha hh,e,hj⟩)
    exact mem_filter.mpr ⟨hu,hbi,hn⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image S g hS
  obtain ⟨e,he,b,hj,hlt⟩ := has_exit Z hD a (mem_filter.mp ha).1
  have hbi : b = i.val := by
    by_contra hn
    exact hlt.not_ge (hmin _ (prop _ ha _ hn _ he hj))
  obtain ⟨w,hw,hmax⟩ := exists_max_image S g hS
  have hs : SourceAt L F g w := by
    intro d hd z hj' hlt'
    by_cases hz : z = i.val
    · have := hmin _ hw
      rw [hz,← hbi] at hlt'
      omega
    exact hlt'.not_ge (hmax _ (prop _ hw _ hz _ hd hj'.symm))
  have hok : o ∉ K := mt (fun h => hk.sub_compl h) ho
  obtain ⟨hw,hw',hn⟩ := mem_filter.mp hw
  obtain ⟨u,d,hud,hu,hd⟩ := source_pair Z hD hok _ hw hs
  have hh := Y.pair_kept u d hud ⟨w,Z.sub hw⟩ hu hd
  exact hn (leaf_color Z hD hk hp hb i hi hl ho c hc _ hh hw')

lemma around_or_source (hk : Private (graph L) Tᶜ K) (hp : Prior L T B) (hb : F ⊆ B)
    (i : ↥D) (hi : P.B.Kept (need A) (node i)) (ho : o ∉ T) :
    Around L B g i.val ∨ SourceAt L F g i.val := by
  by_cases hh : P.T.hasChild ⟨node i,hi⟩
  · left
    obtain ⟨e,d,he,hd,hw⟩ := Y.bypass_child hk hD hp ⟨o,ho⟩ (Z.keeps.trans hb) i hi hh
    exact ⟨Y.edge e,hb (Z.keeps (Y.edge_mem _)),Y.edge d,hb (Z.keeps (Y.edge_mem _)),_,_,
      by rw [← he];exact Y.joins_edge e,by rw [← hd];exact Y.joins_edge d,
      by rw [← he];exact original Z hD e,by rw [← hd];exact original Z hD d,hw⟩
  apply or_iff_not_imp_left.mpr
  intro hn d hd v hj hv
  apply False.elim
  have hv' : v ∈ U := by
    obtain ⟨u,hu,hh⟩ := Z.up d hd
    exact (hh.unique ⟨_,hj,hv⟩) ▸ hu
  have hii : i.val ∈ U := Z.grows ((Y.in_used i).mpr (Y.M.kept hi))
  obtain ⟨e,he,w,hj',hw⟩ := has_exit Z hD _ hii
  have hne : w ≠ i.val := fun he => hw.ne (congrArg g he)
  have hw' : w ∈ U ∨ (w ∉ K ∧ ∃ y ∈ U, (graph L).Adj y w) := by
    by_cases hw₁ : w ∈ U
    · exact .inl hw₁
    have h₁ : w ∉ K := by
      obtain ⟨x,hx,y,hy,hj''⟩ := Z.within _ he
      unfold Ends.joins at hj' hj''
      grind
    exact .inr ⟨h₁,_,hii,hne.symm,e,hj'⟩
  -- The local color argument supplies the outside connection.
  have ha : Around L B g i.val := by
    refine ⟨e,hb he,d,hb hd,w,v,hj',hj,hw,hv,?_⟩
    intro c hc
    exact (all_color Z hD hk hp hb i hi hh ho c hc _ hne hw').trans
      (all_color Z hD hk hp hb i hi hh ho c hc _ (fun h => hv.ne (congrArg g h.symm)) (.inl hv')).symm
  exact hn ha

end Gap.Ear.Sprout
