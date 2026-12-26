import Gap.EarGuardReceipt

/-! # Forest edges to reached members have one parent per component -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E} {F : SimpleGraph V}
   {K U T D H : Finset V} {f : V → V} {r : V}

def Parents (L : Ends V E) (F : SimpleGraph V) (T : Finset V) :=
  ∀ K, Private (graph L) Tᶜ K → Cross F K → ∃ r, SingleRoot (graph L) K r

lemma Parents.first (L : Ends V E) (F : SimpleGraph V) (r : V) :
    Parents L F ({r}ᶜ) := fun K h _ => Roots.first L (graph L) le_rfl r K h

lemma Parents.after (h : Parents L F T) (hf : F ≤ graph L)
    (hk : Private (graph L) Tᶜ K)
    (hd : Collapse L K D f) (hUD : U ⊆ D)
    (hm : ∀ i ∈ D, ∀ j, F.Adj i j → i ∈ U) :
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
  have off (u) (hu : u ∈ H) (v) (he : F.Adj u v) : u ∉ D :=
    fun hd => (mem_sdiff.mp (hh.sub_compl hu)).2 (hm _ hd _ he)
  have outside (u) (hu : u ∈ H) (v) (hv : v ∉ H) (he : F.Adj u v) :
      v ∈ U ∧ f u = v := by
    have hne := off u hu v he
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

lemma Parents.get (h : Parents L F T) (hf : F ≤ graph L)
    (hk : Private (graph L) Tᶜ K) (hy : ∃ y, y ∉ T) :
    ∃ r, SingleRoot F K r ∧ (Cross F K → SingleRoot (graph L) K r) := by
  by_cases hc : Cross F K
  · obtain ⟨r,hr⟩ := h K hk hc
    exact ⟨r,⟨hr.1,fun u hu v hv he => hr.2 u hu v hv (hf he)⟩,fun _ => hr⟩
  obtain ⟨y,hy⟩ := hy
  exact ⟨y,⟨mt (fun h => hk.sub_compl h) hy,fun u hu v hv he =>
    (hc ⟨_,hu,_,hv,he⟩).elim⟩,fun h => (hc h).elim⟩

end Gap.Ear.Layer
