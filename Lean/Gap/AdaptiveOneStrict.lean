import Gap.AdaptiveOneSite

/-! # Equation (6) with just one cubic site and a degree-two corner -/
noncomputable section
namespace Gap.Adaptive.SingleSite
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {p a x y q w u v : V} {S T C : Finset V}

lemma three_edges (hne : p ≠ a) (hd : u ≠ v) (hp : p ∈ T) (ha : a ∈ T)
    (hu : u ∉ T) (hv : v ∉ T) (hy : y ∉ T) (he : H.Adj p y) (hf : H.Adj a u)
    (hg : H.Adj a v) : 3 ≤ d H T := by
  let F := (T ×ˢ Tᶜ).filter fun ij => H.Adj ij.1 ij.2
  let A := ({(p,y),(a,u),(a,v)} : Finset (V × V))
  have hs : A ⊆ F := by
    refine insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_compl.mpr hy⟩,he⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_compl.mpr hu⟩,hf⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_compl.mpr hv⟩,hg⟩
  have hA : A.card = 3 := by simp [A,hne,hd]
  have hF : F.card = d H T := by unfold F;rw [card_filter,sum_product];rfl
  rw [← hF,← hA];exact card_le_card hs

variable (h : SingleSite G p a C)
include h

lemma adjacent (hpa : G.Adj p a) (hxa : x ≠ a) (he : G.Adj p x)
    (hx : x ∈ C) (hs : Safe G p x)
    (ht : ∀ i, G.Adj p i → G.Adj i x → i ≠ a → (neigh G i).card = 3) :
    Strict G p a := by
  let H := breakAt G p x
  have hr := h.reduced hxa he hs
  have hc := hr.2.1
  have hdegree : (neigh H x).card = 2 := by
    have hh := break_eq he {x}
    rw [Shore.singleton,Shore.singleton,h.ordinary x hx hxa] at hh
    simp [he.ne] at hh
    change (neigh (breakAt G p x) x).card = 2
    omega
  by_cases hn : ∃ i, (neigh H i).card = 3
  · by_cases hh : Twin H p x
    · obtain ⟨T,hT,hp,ha⟩ := h.locate he hh (Or.inr ⟨rfl,rfl⟩ : (x = a ∧ a = x) ∨ (x = x ∧ a = a))
      obtain ⟨r,k,har,hend⟩ := hT.arm hc h.sub he hp ha ht hdegree
      exact har.solve h.sub h.ne hr (by rw [hend];exact he)
    exact Adjacent.transfer hpa h.terminal hr.1 he
      (no_twin hc (Shore.down h.sub hr.1) he.ne hr.2.2.1 hdegree hn hh)
  exact h.cycle hr ⟨hpa,fun he => hxa he.2.symm,fun h' => he.ne h'.1⟩ hn

lemma nonadjacent (hpa : ¬G.Adj p a) (hxa : x ≠ a) (hxy : x ≠ y)
    (he : G.Adj p x) (hy : G.Adj p y) (hy' : y ∈ C) (hs : Safe G p x)
    (ha : ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ G.Adj a u ∧ G.Adj a v) :
    Strict G p a := by
  let H := breakAt G p x
  have hr := h.reduced hxa he hs
  have hya : y ≠ a := fun he => hpa (he ▸ hy)
  have cubic (i) (hi : i ∈ C) (hip : i ≠ p) (hia : i ≠ a) (hix : i ≠ x) :
      (neigh H i).card = 3 := by
    have hh := Shore.away he hip hix.symm
    rw [Shore.singleton,Shore.singleton] at hh
    exact hh.trans (h.ordinary _ hi hia)
  have hy3 := cubic _ hy' hy.ne.symm hya hxy.symm
  have no : ¬Twin H p a := by
    intro ht
    obtain ⟨T,hT,hp,hx⟩ := h.locate he ht (Or.inl ⟨rfl,rfl⟩ : (a = a ∧ x = x) ∨ (a = x ∧ x = a))
    have hout (i) (hi : i ∈ C) (hip : i ≠ p) (hia : i ≠ a) : i ∉ T := by
      intro hm
      have hix := ne_of_mem_of_not_mem hm hx
      have hc : i ∈ T.filter (Core H p a) := mem_filter.mpr
        ⟨hm,Or.inr (Or.inr (cubic _ hi hip hia hix))⟩
      have eq : T.filter (Core H p a) = {p,a} := hT.terminal_set hp h.ne
      rw [eq,mem_insert,mem_singleton] at hc
      exact hc.elim hip hia
    have key (i) (hi : i ∈ C) (hai : G.Adj a i) : i ∉ T ∧ H.Adj a i := by
      have hip : i ≠ p := fun he => hpa (he ▸ hai.symm)
      exact ⟨hout i hi hip hai.ne.symm,hai,fun hh => h.ne hh.1.symm,fun hh => hxa hh.1.symm⟩
    obtain ⟨u,hu,v,hv,huv,hau,hav⟩ := ha
    have hj : H.Adj p y := ⟨hy,fun hh => hxy hh.2.symm,fun hh => he.ne hh.1⟩
    have hl := three_edges h.ne huv hp (hT.2.1.mp hp) (key _ hu hau).1 (key _ hv hav).1
      (hout y hy' hy.ne.symm hya) hj (key _ hu hau).2 (key _ hv hav).2
    exact (by have h₂ : d H T = 2 := hT.1;omega)
  obtain ⟨a,o,h₁,h₂,hl⟩ := no_twin hr.2.1 (Shore.down h.sub hr.1) h.ne hr.2.2.1 hr.2.2.2
    ⟨y,hy3⟩ no
  obtain ⟨h₁',h₂'⟩ := lift_states hr.1 h₁ h₂
  exact ⟨a,o,h₁',h₂',hl⟩

/-- One cubic site. When the other site is not adjacent, it suffices
that the degree-two site has both neighbors among the marked corners. -/
theorem strict (f : Shore.Fork G C p u v)
    (ha : ¬ G.Adj p a → ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ G.Adj a i ∧ G.Adj a j)
    (htri : ∀ x ∈ C, G.Adj p x → ∀ i, G.Adj p i → G.Adj i x → i ≠ a → i ∈ C) :
    ∃ m n, Tour G m ∧ OpenTour G p a n ∧
      length m + 2 * length n ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨x,y,hxa,hxy,he,hy,hx,hy',hs⟩ := h.choose f
  by_cases hpa : G.Adj p a
  · exact h.adjacent hpa hxa he hx hs
      (fun i hi hi' hn => h.ordinary i (htri x hx he i hi hi' hn) hn)
  exact h.nonadjacent hpa hxa hxy he hy hy' hs (ha hpa)

end Gap.Adaptive.SingleSite
