import Gap.EarMultiTour

/-! # Prescribed incidences in recursive block steps

A step that reaches any mandatory vertex of its block reaches all
mandatory vertices of the block. In the remaining graph every component
has at most one old vertex on its prescribed boundary.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E} {F : SimpleGraph V}
   {K U T D H : Finset V} {f : V → V} {r : V}

def SingleRoot (F : SimpleGraph V) (K : Finset V) (r : V) :=
  r ∉ K ∧ ∀ i ∈ K, ∀ j ∉ K, F.Adj i j → j = r

def Roots (L : Ends V E) (F : SimpleGraph V) (T : Finset V) :=
  ∀ K, Private (graph L) Tᶜ K → ∃ r, SingleRoot F K r

lemma Roots.first (L : Ends V E) (F : SimpleGraph V) (hf : F ≤ graph L) (r : V) :
    Roots L F ({r}ᶜ) := by
  intro K hk
  refine ⟨r,fun h => hk.outside _ h (by simp),?_⟩
  intro i hi j hj he
  have h := (hk.closed _ hi _ (hf he)).resolve_right hj
  simpa using h

lemma Roots.after (h : Roots L F T) (hf : F ≤ graph L)
    (hk : Private (graph L) Tᶜ K)
    (hd : Collapse L K D f) (hUD : U ⊆ D)
    (hm : ∀ i ∈ D, ∀ j, F.Adj i j → i ∈ U) :
    Roots L F (T \ U) := by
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
  obtain ⟨r,hr,_⟩ := h K hk
  by_cases hcross : ∃ i ∈ H, ∃ j ∉ H, F.Adj i j
  · obtain ⟨i,hi,j,hj,he⟩ := hcross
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
    exact ⟨j,hj,fun u hu v hv h => (outside u hu v hv h).2.symm.trans (eq _ hu)⟩
  exact ⟨r,fun h => hr (hHK h),fun u hu v hv h => (hcross ⟨u,hu,v,hv,h⟩).elim⟩

end Gap.Ear
