import Gap.AdaptivePeripheral

/-! # Connectivity after deleting a vertex in a rim or a kernel -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP GraphicTSP.Matching Shortcut
open scoped Classical
variable {J : MGraph} {S : Finset ℕ} {x y v : ℕ}

def component (J : MGraph) (S : Finset ℕ) (x : ℕ) :=
  S.filter (J.Linked (· ∈ internalLabels J S) x)

lemma separated (hv : x ∈ S) (_hw : y ∈ S)
    (hn : ¬ J.Linked (· ∈ internalLabels J S) x y) :
    ∃ U ⊆ S, U.Nonempty ∧ y ∉ U ∧ ∀ i, Touch J U i → i ∉ S := by
  refine ⟨component J S x,filter_subset _ _,⟨x,mem_filter.mpr ⟨hv,MGraph.Linked.refl _ _⟩⟩,
    fun hi => hn (mem_filter.mp hi).2,?_⟩
  rintro i ⟨hi,u,hu,f,hf⟩ hiS
  obtain ⟨huS,hl⟩ := mem_filter.mp hu
  have hm : f ∈ internalLabels J S := by
    rcases hf with hh|hh <;> simp [internalLabels,hh,hiS,huS]
  have he := MGraph.linked_ends (S := (· ∈ internalLabels J S)) hm
  apply hi
  refine mem_filter.mpr ⟨hiS,hl.trans ?_⟩
  rcases hf with hh|hh <;> rw [hh] at he
  · exact he.symm
  · exact he

theorem ThreeConnected.delete (h : J.WF) (hc : ThreeConnected J) (v : ℕ) :
    Together J (J.verts.toFinset.erase v) := by
  intro x hx y hy
  by_contra hn
  obtain ⟨U,hu,hne,hy',ht⟩ := separated hx hy hn
  obtain ⟨i,j,_,hi,hj,_,hij,_⟩ := hc U (hu.trans (erase_subset _ _)) hne
    ⟨y,List.mem_toFinset.mp (mem_erase.mp hy).2,hy',fun hi => ht y hi hy⟩
  have eq (k) (hk : Touch J U k) : k = v :=
    by_contra fun hne => ht _ hk (mem_erase.mpr ⟨hne,List.mem_toFinset.mpr (hk.vert h)⟩)
  exact hij ((eq i hi).trans (eq j hj).symm)

lemma Together.edge (ht : Together J S) {U : Finset ℕ} (hn : U.Nonempty) (hs : U ⊆ S)
    (hv : v ∈ S) (hvn : v ∉ U) :
    ∃ f ∈ internalLabels J S, Crosses J U.toList f := by
  by_contra! h
  obtain ⟨x,hx⟩ := hn
  have along (f) (hf : f ∈ internalLabels J S) :
      (J.ends f).1 ∈ U ↔ (J.ends f).2 ∈ U := by
    have := h f hf
    simp only [Crosses,mem_toList] at this
    tauto
  exact hvn ((MGraph.Linked.iff_of_forall along (ht _ (hs hx) _ hv)).mp hx)

lemma Together.delete (ht : Together J S) (h : J.WF) (H : InducedRim J S)
    (hv : v ∈ S) : Together J (S.erase v) := by
  intro x hx y hy
  by_contra hn
  obtain ⟨U,hu,hnU,hy',htu⟩ := separated hx hy hn
  have hsub := hu.trans (erase_subset _ _)
  let W := S.erase v \ U
  have hsubW : W ⊆ S := sdiff_subset.trans (erase_subset _ _)
  have hnv : v ∉ U := fun h' => notMem_erase _ _ (hu h')
  have hnw : v ∉ W := fun h' => notMem_erase _ _ (mem_sdiff.mp h').1
  let P := internalLabels J S
  let A := P.filter (fun f => J.Incident f v)
  let C := P.filter (Crosses J U.toList)
  have two : A.card = 2 := (degree_eq P v).trans (H _ hv)
  have htouch (i) (hi : i ∈ S) (hiv : i ≠ v) (hiu : i ∉ U)
      (j) (hj : j ∈ U) (f) (he : Joins f i j) : False :=
    htu i ⟨hiu,j,hj,f,he⟩ (mem_erase.mpr ⟨hiv,hi⟩)
  have link (f) (hf : f ∈ P) : Crosses J U.toList f → J.Incident f v ∧ ¬ Crosses J W.toList f := by
    obtain ⟨hl,hr⟩ := (mem_filter.mp hf).2
    have h₁ := htouch _ hl
    have h₂ := htouch _ hr
    have ha : (J.ends f).1 ∉ U → (J.ends f).2 ∈ U → (J.ends f).1 = v :=
      fun h' h'' => by_contra fun hne => h₁ hne h' _ h'' f (.inl rfl)
    have hb : (J.ends f).2 ∉ U → (J.ends f).1 ∈ U → (J.ends f).2 = v :=
      fun h' h'' => by_contra fun hne => h₂ hne h' _ h'' f (.inr rfl)
    simp only [Crosses,mem_toList,W,mem_sdiff,mem_erase,MGraph.Incident]
    grind
  obtain ⟨f,hf,hfc⟩ := ht.edge hnU hsub hv hnv
  obtain ⟨g,hg,hgc⟩ := ht.edge (show W.Nonempty from ⟨y,mem_sdiff.mpr ⟨hy,hy'⟩⟩) hsubW hv hnw
  have hg' : g ∈ A := by
    refine mem_filter.mpr ⟨hg,?_⟩
    obtain ⟨hl,hr⟩ := (mem_filter.mp hg).2
    have hh := link g hg
    simp only [Crosses,mem_toList,W,mem_sdiff,mem_erase,MGraph.Incident] at hgc hh ⊢
    grind
  have hp : 0 < C.card := card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hfc⟩⟩
  have hC : C ⊆ A.erase g := by
    intro e he
    obtain ⟨he,hc⟩ := mem_filter.mp he
    obtain ⟨hi,hh⟩ := link e he hc
    exact mem_erase.mpr ⟨fun heq => hh (heq.symm ▸ hgc),mem_filter.mpr ⟨he,hi⟩⟩
  have le := card_le_card hC
  rw [card_erase_of_mem hg',two] at le
  let F (i : J.Edge) := i ∈ P
  let decF : DecidablePred F := fun _ => Classical.propDecidable _
  have hs := sum_degIn h.fst_ne_snd F U
  have eq : (univ.filter fun f => F f ∧ ((J.ends f).1 ∈ U ↔ (J.ends f).2 ∉ U)) = C := by
    ext i; simp [F,C,Crosses]
  have he (i) (hi : i ∈ U) : degIn J F i = 2 := H _ (hsub hi)
  rw [eq,sum_congr rfl he,sum_const,smul_eq_mul] at hs
  omega

end Gap.Adaptive.Peripheral
