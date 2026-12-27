import Gap.AdaptiveDelete

/-! # A bipolar order on a contracted graph

Vertices with the same image under π are contracted. We use only
connectivity after the deletion of each fibre. An auxiliary edge
between the two prescribed ends is permitted.
-/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP
open scoped Classical
variable {J : MGraph} {W : Finset ℕ} {π : ℕ → ℕ} {x y : ℕ}

structure Numbered (J : MGraph) (W : Finset ℕ) (π : ℕ → ℕ) (x y : ℕ) (r : ℕ → ℕ) : Prop where
  eq : ∀ u ∈ W, ∀ v ∈ W, r u = r v ↔ π u = π v
  high : ∀ u ∈ W, π u ≠ π x → r u < r x
  low : ∀ u ∈ W, π u ≠ π y → r y < r u
  middle : ∀ v ∈ W, π v ≠ π x → π v ≠ π y →
    (∀ w ∈ W, π w = π v → w = v) →
      (∃ u ∈ W, ∃ f : J.Edge, Joins f v u ∧ r u < r v) ∧
      (∃ u ∈ W, ∃ f : J.Edge, Joins f v u ∧ r v < r u)

private def quotientGraph (J : MGraph) (W : Finset ℕ) (π : ℕ → ℕ) (x y : ℕ) :
    SimpleGraph ↥(W.image π) where
  Adj u v := u ≠ v ∧
    ((∃ i ∈ W, ∃ j ∈ W, ∃ f : J.Edge, Joins f i j ∧ π i = u.val ∧ π j = v.val) ∨
     (π x = u.val ∧ π y = v.val) ∨ (π y = u.val ∧ π x = v.val))
  symm := ⟨by
    rintro u v ⟨hne,h⟩
    refine ⟨hne.symm,?_⟩
    rcases h with ⟨i,hi,j,hj,f,hf,hu,hv⟩|h|h
    · exact Or.inl ⟨j,hj,i,hi,f,Or.symm hf,hv,hu⟩
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma quotient_connected (h : ∀ i ∈ W.image π, Together J (W.filter fun v => π v ≠ i)) :
    TwoConnected (quotientGraph J W π x y) := by
  rintro r S _ ⟨a,ha⟩ ⟨b,hb,hbr⟩
  rename_i hr
  by_contra hn
  let U := W.filter fun v => π v ≠ r.val
  let P (i) := ∃ u ∈ S, π i = u.val
  have step (i) (hi : i ∈ U) (j) (hj : j ∈ U) (f : J.Edge) (hf : Joins f i j)
      (hp : P i) : P j := by
    obtain ⟨u,hu,he⟩ := hp
    obtain ⟨hw,hne⟩ := mem_filter.mp hj
    let v : ↥(W.image π) := ⟨π j,mem_image_of_mem π hw⟩
    by_cases hv : v ∈ S
    · exact ⟨v,hv,rfl⟩
    have huv : u ≠ v := ne_of_mem_of_not_mem hu hv
    exact (hn ⟨u,hu,v,hv,fun hh => hne (congrArg Subtype.val hh),huv,
      Or.inl ⟨i,(mem_filter.mp hi).1,j,hw,f,hf,he,rfl⟩⟩).elim
  obtain ⟨i,hi,hi'⟩ := mem_image.mp a.property
  obtain ⟨j,hj,hj'⟩ := mem_image.mp b.property
  have hiU : i ∈ U := mem_filter.mpr ⟨hi,fun he =>
    (ne_of_mem_of_not_mem ha hr) (Subtype.ext (hi'.symm.trans he))⟩
  have hjU : j ∈ U := mem_filter.mpr ⟨hj,fun he => hbr (Subtype.ext (hj'.symm.trans he))⟩
  have along (f) (hf : f ∈ internalLabels J U) : P (J.ends f).1 ↔ P (J.ends f).2 := by
    obtain ⟨hl,hr⟩ := (mem_filter.mp hf).2
    exact ⟨step _ hl _ hr f (.inl rfl),step _ hr _ hl f (.inr rfl)⟩
  have hl := h _ r.property i hiU j hjU
  obtain ⟨v,hv,he⟩ := (MGraph.Linked.iff_of_forall along hl).mp ⟨a,ha,hi'⟩
  exact hb ((show v = b from Subtype.ext (he.symm.trans hj')) ▸ hv)

theorem number (h : ∀ i ∈ W.image π, Together J (W.filter fun v => π v ≠ i))
    (hx : x ∈ W) (hy : y ∈ W) (hne : π x ≠ π y) :
    ∃ r, Numbered J W π x y r := by
  let idx (i) (hi : i ∈ W) : ↥(W.image π) := ⟨π i,mem_image_of_mem π hi⟩
  let G := quotientGraph J W π x y
  have he : G.Adj (idx x hx) (idx y hy) :=
    ⟨fun hh => hne (congrArg Subtype.val hh),Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  obtain ⟨f,hf,down,up⟩ := exists_st_of_adj (quotient_connected h) he
  let r (i) := if hi : π i ∈ W.image π then f ⟨π i,hi⟩ else 0
  have eq (i) (hi : i ∈ W) : r i = f (idx i hi) := dite_eq_left (mem_image_of_mem π hi)
  have ext {u v : ↥(W.image π)} (hne : u ≠ v) : f u ≠ f v := hf.ne hne
  obtain ⟨t,_,ht⟩ := exists_max_image univ f ⟨idx x hx,mem_univ _⟩
  obtain ⟨s,_,hs⟩ := exists_min_image univ f ⟨idx y hy,mem_univ _⟩
  have ht' : t = idx x hx := by
    by_contra hn
    obtain ⟨v,_,hv⟩ := up t hn
    exact hv.not_ge (ht _ (mem_univ _))
  have hs' : s = idx y hy := by
    by_contra hn
    obtain ⟨v,_,hv⟩ := down s hn
    exact hv.not_ge (hs _ (mem_univ _))
  subst t s
  refine ⟨r,?_,?_,?_,?_⟩
  · intro i hi j hj
    rw [eq i hi,eq j hj,hf.eq_iff]
    exact ⟨fun h' => congrArg Subtype.val h',fun hh => Subtype.ext hh⟩
  · intro i hi hn
    rw [eq i hi,eq x hx]
    exact lt_of_le_of_ne (ht _ (mem_univ _)) (ext (fun he => hn (congrArg Subtype.val he)))
  · intro i hi hn
    rw [eq i hi,eq y hy]
    exact lt_of_le_of_ne (hs _ (mem_univ _)) (ext (fun he => hn (congrArg Subtype.val he.symm)))
  intro v hv hx' hy' single
  have aux (w) (hw : G.Adj (idx v hv) w) :
      ∃ u ∈ W, ∃ e : J.Edge, Joins e v u ∧ r u = f w := by
    rcases hw.2 with ⟨i,hi,j,hj,e,he,heq,hw'⟩|h|h
    · obtain rfl := single _ hi heq
      exact ⟨j,hj,e,he,(eq _ hj).trans (congrArg f (Subtype.ext hw'))⟩
    · exact (hx' h.1.symm).elim
    · exact (hy' h.1.symm).elim
  obtain ⟨u,hu,hlo⟩ := down (idx v hv) (fun he => hy' (congrArg Subtype.val he))
  obtain ⟨w,hw,hhi⟩ := up (idx v hv) (fun he => hx' (congrArg Subtype.val he))
  obtain ⟨i,hi,e,he,hi'⟩ := aux _ hu
  obtain ⟨j,hj,g,hg,hj'⟩ := aux _ hw
  exact ⟨⟨i,hi,e,he,by rw [hi',eq v hv];exact hlo⟩,⟨j,hj,g,hg,by rw [hj',eq v hv];exact hhi⟩⟩

end Gap.Adaptive.Peripheral
