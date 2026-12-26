import Gap.EarSproutFrame

/-! # Every source is a retained pair -/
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


lemma has_exit (v) (hv : v ∈ U) : ∃ d ∈ F, Leads L g d v := by
  by_cases h : v ∈ Y.used
  · obtain ⟨e,he⟩ := Y.below ⟨_,Y.used_sub h⟩ h
    refine ⟨_,Z.keeps (Y.edge_mem e),?_⟩
    rw [← show Y.start e = v from he]
    exact ⟨_,Y.joins_edge _,original Z hD _⟩
  exact Z.remote _ hv h

lemma source_pair (ho : o ∉ K) (v) (hv : v ∈ U) (hs : SourceAt L F g v) :
    ∃ u d : Y.Index, u ≠ d ∧ Y.start u = v ∧ Y.start d = v := by
  have hvk := hD (Z.sub hv)
  obtain ⟨e,he,hh⟩ := has_exit Z hD v hv
  have h' : ∃ d ∈ F, Leads L g d v ∧ e ≠ d := by
    by_contra! hn
    have heq : v = v ↔ o = v := by
      apply Z.solid (· = v) e _ _ v hv o ho
      · intro x hx y hy
        exact iff_of_false (ne_of_mem_of_not_mem hvk hx).symm (ne_of_mem_of_not_mem hvk hy).symm
      intro d hd hde
      obtain ⟨u,hu,w,hj,hl⟩ := Z.up _ hd
      apply (same_iff hj _).mpr
      exact iff_of_false (fun he => hde (hn d hd (he ▸ (show Leads L g d u from ⟨_,hj,hl⟩))).symm)
        (by rintro rfl;exact hs d hd u hj hl)
    exact ho ((heq.mp rfl).symm ▸ hvk)
  obtain ⟨d,hd,hd',hne⟩ := h'
  have hmem : v ∈ Y.used := by
    by_contra h
    have aux (a) (ha : Leads L g a v) : a ∉ Y.labels := by
      intro hh
      obtain ⟨u,_,hu⟩ := starts Z hD hh ha
      exact h (hu ▸ Y.start_used u)
    exact hne (Z.unique v e he (aux _ hh) hh d hd (aux _ hd') hd')
  by_cases he' : e ∈ Y.labels
  · by_cases hd'' : d ∈ Y.labels
    · obtain ⟨u,rfl,hu⟩ := starts Z hD he' hh
      obtain ⟨w,rfl,hw⟩ := starts Z hD hd'' hd'
      exact ⟨u,w,fun h => hne (congrArg _ h),hu,hw⟩
    obtain ⟨u,w,hne,hu,hw,_⟩ := Z.valid v hmem _ hd hd'' hd'
    exact ⟨_,_,hne,hu,hw⟩
  obtain ⟨u,w,hne,hu,hw,_⟩ := Z.valid v hmem _ he he' hh
  exact ⟨_,_,hne,hu,hw⟩

variable [Fintype V]

lemma old_color (hk : Private (graph L) Tᶜ K) (hp : Prior L T B) (_hb : F ⊆ B)
    (hi : i ∈ U) (ho : o ∉ T) (c : V → Prop)
    (hc : ∀ a ∈ B, L.a a ≠ i → L.b a ≠ i → Same L c a)
    (v) (hv : v ∉ K) (hw : ∃ y ∈ U, (graph L).Adj y v) : c v ↔ c o := by
  obtain ⟨y,hy,ha⟩ := hw
  exact hp _ (hk.sub_compl (hD (Z.sub hi))) c hc _ (mem_compl.mp
    ((hk.closed _ (hD (Z.sub hy)) _ ha).resolve_right hv)) _ ho

lemma leaf_color (hk : Private (graph L) Tᶜ K) (hp : Prior L T B) (hb : F ⊆ B)
    (i : ↥D) (hi : P.B.Kept (need A) (node i))
    (hl : ¬ P.T.hasChild ⟨node i,hi⟩) (ho : o ∉ T) (c : V → Prop)
    (hc : ∀ a ∈ B, L.a a ≠ i.val → L.b a ≠ i.val → Same L c a)
    (v : ↥D) (hv : P.B.Kept (need A) (node v)) (hne : v.val ≠ i.val) : c v.val ↔ c o := by
  induction v using WellFounded.induction (measure (fun v : ↥D => Y.level v.val)).wf with
  | h v ih =>
    obtain ⟨u,hu,ht⟩ := Y.branch ⟨node v,hv⟩ (P.node_ne v).1 (P.node_ne v).2
    have hu' : Y.start u = v.val := Y.start_eq hu
    have hj := Y.joins_edge u
    rw [hu'] at hj
    have hii : i.val ∈ U := Z.grows ((Y.in_used i).mpr (Y.M.kept hi))
    have hv' : v.val ∈ U := hu' ▸ Z.grows (Y.start_used u)
    have hh : Y.stop u ≠ i.val := by
      intro he
      have hm := Y.stop_node u (he.symm ▸ hD i.property)
      have heq : Y.head u.val = node i := hm.trans (congrArg node (Subtype.ext he))
      exact hl ⟨⟨node v,hv⟩,fun h => hne (congrArg Subtype.val (Option.some.inj
        (Option.some.inj (congrArg Subtype.val h)))),Subtype.ext (ht.symm.trans heq)⟩
    have h₀ : c v.val ↔ c (Y.stop u) := by
      apply (same_iff hj c).mp
      apply hc _ (hb (Z.keeps (Y.edge_mem u))) <;> unfold Ends.joins at hj <;> grind
    apply h₀.trans
    by_cases hz : Y.stop u ∈ K
    · have hlt := Y.descends _ hz
      rw [hu'] at hlt
      have hkept : P.B.Kept (need A) (node ⟨_,Y.stop_mem u hz⟩) := by
        rw [← Y.stop_node u hz,ht]
        exact (P.T.parent ⟨node v,hv⟩).property
      exact ih _ hlt hkept hh
    exact old_color Z hD hk hp hb hii ho c hc _ hz
      ⟨_,hv',ne_of_mem_of_not_mem (hD v.property) hz,_,hj⟩

end Gap.Ear.Sprout
