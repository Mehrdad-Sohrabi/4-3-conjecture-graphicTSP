import Gap.EarTrunkSide

/-! # Forest edges to reached members have one parent per component -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E} {F : SimpleGraph V}
   {K U T D H : Finset V} {f : V → V} {r : V}

lemma Parents.afterTrunk (h : Parents L F T) (hf : F ≤ graph L)
    (hk : Private (graph L) Tᶜ K)
    (hd : Collapse L K D f) (hUD : U ⊆ D)
    (hm : ∀ i ∈ D, ∀ j, (j ∈ D ∨ j ∉ K) → F.Adj i j → i ∈ U) :
    Parents L F (T \ U) := by
  intro H hh
  have hsub : H ⊆ T := hh.sub_compl.trans sdiff_subset
  by_cases hi : Disjoint H K
  · refine h H ⟨fun x hx => mt mem_compl.mp (not_not.mpr (hsub hx)),?_,hh.conn⟩
    intro i hi' j he
    rcases hh.closed _ hi' _ he with h'|h'
    · by_cases hj : j ∈ T
      · have hj' : j ∈ U := by_contra fun hx => (mem_compl.mp h') (mem_sdiff.mpr ⟨hj,hx⟩)
        exact (disjoint_left.mp hi hi' ((hk.closed _ (hd.sub (hUD hj')) _ he.symm).resolve_left
          (mt mem_compl.mp (not_not.mpr (hsub hi'))))).elim
      exact .inl (mem_compl.mpr hj)
    exact .inr h'
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hi
  have hHK : H ⊆ K := by
    intro y hy
    by_contra hn
    obtain ⟨u,_,hu',v,hv,hv',he⟩ := hh.conn K ⟨_,hx,hx'⟩ ⟨_,hy,hn⟩
    exact mem_compl.mp ((hk.closed _ hu' _ he).resolve_right hv') (hsub hv)
  intro hcross
  obtain ⟨i,hi,j,hj,he⟩ := hcross
  have off (u) (hu : u ∈ H) (v) (hv : v ∉ H) (he : F.Adj u v) : u ∉ D := by
    intro hd'
    have hv' : v ∈ D ∨ v ∉ K := by
      by_cases hvk : v ∈ K
      · have hvm : v ∈ U := by_contra fun h₀ =>
          mem_compl.mp ((hh.closed _ hu _ (hf he)).resolve_right hv)
            (mem_sdiff.mpr ⟨hk.sub_compl hvk,h₀⟩)
        exact .inl (hUD hvm)
      exact .inr hvk
    exact (mem_sdiff.mp (hh.sub_compl hu)).2 (hm _ hd' _ hv' he)
  have outside (u) (hu : u ∈ H) (v) (hv : v ∉ H) (he : F.Adj u v) :
      v ∈ U ∧ f u = v := by
    have hne := off u hu v hv he
    have hvk : v ∈ K := by_contra fun hh => hne (hd.exterior _ (hHK hu) _ hh (hf he))
    have hvm : v ∈ U := by_contra fun h₀ =>
      mem_compl.mp ((hh.closed _ hu _ (hf he)).resolve_right hv)
        (mem_sdiff.mpr ⟨hk.sub_compl hvk,h₀⟩)
    have he' : f u = f v := by_contra fun h₀ => hne (hd.common _ (hHK hu) _ hvk (hf he) h₀)
    exact ⟨hvm,he'.trans (hd.fixes _ (hUD hvm))⟩
  obtain ⟨hj',hfij⟩ := outside i hi j hj he
  have eq (z) (hz : z ∈ H) : f z = j := by
    by_contra hn
    obtain ⟨u,hu',hu₁,v,hv,hv₁,he⟩ := hh.conn (H.filter fun z => f z = j)
      ⟨i,hi,mem_filter.mpr ⟨hi,hfij⟩⟩ ⟨z,hz,by simp [hn]⟩
    have huj := (mem_filter.mp hu₁).2
    have hdu := hd.common _ (hHK hu') _ (hHK hv) he
      (fun h => hv₁ (mem_filter.mpr ⟨hv,h.symm.trans huj⟩))
    have hue := (hd.fixes _ hdu).symm.trans huj
    exact hj (hue ▸ hu')

  refine ⟨j,hj,?_⟩
  intro u hu v hv h
  have hne : u ∉ D := fun hh => hj (((hd.fixes _ hh).symm.trans (eq _ hu)) ▸ hu)
  have hvk : v ∈ K := by_contra fun hh => hne (hd.exterior _ (hHK hu) _ hh h)
  have hvm : v ∈ U := by_contra fun h₀ =>
    mem_compl.mp ((hh.closed _ hu _ h).resolve_right hv)
      (mem_sdiff.mpr ⟨hk.sub_compl hvk,h₀⟩)
  have he' : f u = f v := by_contra fun h₀ => hne (hd.common _ (hHK hu) _ hvk h h₀)
  exact (he'.trans (hd.fixes _ (hUD hvm))).symm.trans (eq _ hu)


end Gap.Ear.Layer

namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool} {A : V → Prop}

variable (Z : Rail L F)
variable [Fintype V]
theorem loadTrunk (hd : Block L K D f) (hk : Cohesive (graph L) K) (hl : ∀ e, L.a e ≠ L.b e)
    (hs : Request L K side) (hr : SingleRoot F K r) (hf : F ≤ graph L) (ha : Forest.Acyclic F)
    (hm : ∀ i ∈ D, ∀ j ∈ D, F.Adj i j → A i) (z : ↥D) (hz : A z.val) :
    ∃ P : Plan L K D side A F r, Loaded Z P := by
  have hc := split_preserves (hd.nonseparable hk hl hs) (hd.proper hs)
  let J := graph (pair L K D side)
  have hrd : r ∉ D := fun h => hr.1 (hd.sub h)
  have hab : (rods F r J (pick Z r side)).Adj (leftRoot D) (rightRoot D) :=
    ⟨⟨by simp [leftRoot,rightRoot],none,.inl ⟨rfl,rfl⟩⟩,.inl rfl⟩
  obtain ⟨B,u,hu,hup,huz,hadj,hF⟩ :=
    rooted_pair (F:=rods F r J (pick Z r side)) (z:=node z) hc.1.connected
      (fun _ _ h => h.1) (acyclic ha hrd J _) hab
  have held (i : ↥D) (j : V) (hj : j ∈ D ∨ j ∉ K) (he : F.Adj i.val j) :
      ∃ (d : Live L K D) (w : Pt D), Z.label i.val j = some d.val ∧ L.joins d.val i.val j ∧
      (pair L K D side).joins (some d) (node i) w ∧
      fold r w = j ∧ B.Kept (need A) w ∧ (B.parent (node i) = w ∨ B.parent w = node i) := by
    obtain ⟨d,hz',hj',hjw⟩ := carry Z hd.sub side i j hj he
    let w := point L K D side d j
    have hne : fold r (node i) ≠ r := ne_of_mem_of_not_mem i.property hrd
    have hww : w.getD none = view D j := movement _ _ _
    have hwr (hh : j ∉ D) : j = r :=
      hr.2 _ (hd.sub i.property) _ (hj.resolve_left hh) he
    have hw : fold r w = j := by
      rw [fold,hww]
      by_cases hi : j ∈ D
      · rw [view_mem hi];rfl
      rw [view_none.mpr hi]
      exact (hwr hi).symm
    have h₀ : (rods F r J (pick Z r side)).Adj (node i) w := by
      have hh : node i ≠ w := fun h => he.ne ((congrArg (fold r) h).trans hw)
      refine ⟨⟨hh,_,hjw⟩,.inr ⟨by rw [hw];exact he,fun h => (hne h).elim,fun h => ?_⟩⟩
      have hjr := hw.symm.trans h
      rw [pick,show fold r (node i) = i.val from rfl,← hjr,hz',show w = _ from
        point_out (side:=side) d (fun hi => hrd (hjr ▸ hi))]
      rfl
    refine ⟨d,w,hz',hj',hjw,hw,?_,hF _ _ h₀⟩
    rcases hj with hj|hj
    · exact B.keep _ _ ⟨⟨j,hj⟩,eq_node hrd hw,hm _ hj _ i.property he.symm⟩
    have h' : w = B.root ∨ w = u := by
      have := fold_root hrd (hw.trans (hr.2 _ (hd.sub i.property) _ hj he))
      grind
    rcases h' with h|h
    · exact .inl h
    exact .inr ⟨node z,⟨z,rfl,hz⟩,h.symm ▸ huz⟩
  refine ⟨⟨B,u,hu,hup,⟨z,hz,huz⟩,hadj,?_⟩,⟨held⟩⟩
  intro i hn j he
  obtain ⟨_,w,_,_,_,hh⟩ := held i j (exposed hd.toCollapse hr.1 i hn j (hf he)) he
  exact ⟨w,hh⟩

end Gap.Ear.Layer
