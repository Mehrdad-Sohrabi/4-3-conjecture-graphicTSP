import Gap.Connectivity

/-!
# Bipolar orderings

Start with the ordered edge t < s. A maximal partially numbered set can
always be extended by an ear if any vertex remains. We certify the ear
incrementally by inserting each new vertex immediately after its predecessor.
Only the order matters, so we can leave gaps in the numbering.
-/

namespace Gap
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

namespace Numbering

section
omit [Fintype V]

/-- An open ear has a last vertex x awaiting its larger neighbor.
Setting x = s gives a finished numbering on S. -/
structure Partial (G : SimpleGraph V) (s t x : V) (S : Finset V) (f : V → ℕ) : Prop where
  lo : t ∈ S
  hi : s ∈ S
  tip : x ∈ S
  inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j
  down : ∀ i ∈ S, i ≠ t → ∃ j ∈ S, G.Adj i j ∧ f j < f i
  up : ∀ i ∈ S, i ≠ s → i ≠ x → ∃ j ∈ S, G.Adj i j ∧ f i < f j

variable {S : Finset V} {x y : V} {f : V → ℕ}

lemma start (hst : G.Adj s t) : ∃ f : V → ℕ, Partial G s t s {s,t} f := by
  have hne : s ≠ t := hst.ne
  refine ⟨fun v => if v = s then 1 else 0, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro i hi j hj
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all
  · intro i hi hit
    have h : i = s := by simpa [hit] using hi
    subst i
    exact ⟨t, by simp, hst, by simp [hne.symm]⟩
  · intro i hi his _
    have h : i = t := by simpa [his] using hi
    subst i
    exact ⟨s, by simp, hst.symm, by simp [hne.symm]⟩

omit [DecidableEq V] in
lemma reopen (p : Partial G s t s S f) (hx : x ∈ S) : Partial G s t x S f :=
  ⟨p.lo, p.hi, hx, p.inj, p.down, fun i hi his _ => p.up i hi his his⟩

lemma finish (p : Partial G s t x S f) (hy : y ∈ S) (hxy : G.Adj x y)
    (hlt : f x < f y) : Partial G s t s S f := by
  refine ⟨p.lo, p.hi, p.hi, p.inj, p.down, ?_⟩
  intro i hi his _
  by_cases h : i = x
  · subst i
    exact ⟨y,hy,hxy,hlt⟩
  exact p.up i hi his h

lemma extend (p : Partial G s t x S f) (hy : y ∉ S) (hxy : G.Adj x y) :
    ∃ g : V → ℕ, Partial G s t y (insert y S) g ∧
      ∀ j ∈ S, f x < f j → g y < g j := by
  let g := fun v => if v = y then 2*f x + 1 else 2*f v
  have gy : g y = 2*f x + 1 := by simp [g]
  have old (v : V) (hv : v ∈ S) : g v = 2*f v := by
    have h : v ≠ y := fun he => hy (he ▸ hv)
    simp [g,h]
  have hnew : g x < g y := by rw [old x p.tip, gy]; omega
  refine ⟨g, ?_, ?_⟩
  · refine ⟨mem_insert_of_mem p.lo, mem_insert_of_mem p.hi, mem_insert_self _ _, ?_, ?_, ?_⟩
    · intro i hi0 j hj0 he
      rcases mem_insert.mp hi0 with rfl|hi <;> rcases mem_insert.mp hj0 with rfl|hj
      · rfl
      · rw [gy, old _ hj] at he
        omega
      · rw [gy, old _ hi] at he
        omega
      · rw [old _ hi, old _ hj] at he
        exact p.inj _ hi _ hj (by omega)
    · intro i hi hit
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨x, mem_insert_of_mem p.tip, hxy.symm, hnew⟩
      obtain ⟨j,hj,hadj,hlt⟩ := p.down i hi hit
      exact ⟨j, mem_insert_of_mem hj, hadj, by rw [old _ hi, old _ hj]; omega⟩
    · intro i hi his hiy
      have hi' := (mem_insert.mp hi).resolve_left hiy
      by_cases hix : i = x
      · subst i
        exact ⟨y, mem_insert_self _ _, hxy, hnew⟩
      obtain ⟨j,hj,hadj,hlt⟩ := p.up i hi' his hix
      exact ⟨j, mem_insert_of_mem hj, hadj, by rw [old _ hi', old _ hj]; omega⟩
  · intro j hj hlt
    rw [gy, old _ hj]
    omega

/-- R consists of vertices reachable by open ears from u. Each endpoint
has its own witness, with all intermediate vertices still inside R. -/
structure Frontier (G : SimpleGraph V) (s t u : V) (S : Finset V) (f : V → ℕ)
    (R : Finset V) : Prop where
  nonempty : R.Nonempty
  outside : ∀ v ∈ R, v ∉ S
  reach : ∀ v ∈ R, ∃ A : Finset V, ∃ g : V → ℕ,
    S ⊆ A ∧ A ⊆ S ∪ R ∧ Partial G s t v A g ∧
      ∀ j ∈ S, f u < f j → g v < g j

variable {R : Finset V} {u : V}

lemma frontier_first (p : Partial G s t s S f) (hu : u ∈ S) (hx : x ∉ S)
    (hux : G.Adj u x) : Frontier G s t u S f {x} := by
  refine ⟨singleton_nonempty x, ?_, ?_⟩
  · intro v hv
    rwa [mem_singleton.mp hv]
  · intro v hv
    rw [mem_singleton.mp hv]
    obtain ⟨g,hg,hgap⟩ := extend (reopen p hu) hx hux
    exact ⟨insert x S,g, subset_insert _ _, by simp, hg,hgap⟩

lemma frontier_step (p : Frontier G s t u S f R) (hx : x ∈ R) (hy : y ∉ R)
    (hys : y ∉ S) (hxy : G.Adj x y) : Frontier G s t u S f (insert y R) := by
  have hsub : S ∪ R ⊆ S ∪ insert y R := union_subset_union_right (subset_insert _ _)
  refine ⟨insert_nonempty _ _, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact hys
    exact p.outside v hv
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · obtain ⟨A,g,hSA,hA,hg,hgap⟩ := p.reach x hx
      have hvA : v ∉ A := fun h => (mem_union.mp (hA h)).elim hys hy
      obtain ⟨g',hg',hgap'⟩ := extend hg hvA hxy
      refine ⟨insert v A,g', Subset.trans hSA (subset_insert _ _), ?_,hg',?_⟩
      · exact insert_subset (by simp) (Subset.trans hA hsub)
      · exact fun j hj hlt => hgap' j (hSA hj) (hgap j hj hlt)
    · obtain ⟨A,g,hSA,hA,hg,hgap⟩ := p.reach v hv
      exact ⟨A,g,hSA,Subset.trans hA hsub,hg,hgap⟩

end

variable {S : Finset V} {x y u : V} {f : V → ℕ}

omit [DecidableEq V] in
lemma maximal_set (P : Finset V → Prop) (hex : ∃ A, P A) :
    ∃ A, P A ∧ ∀ B, P B → B.card ≤ A.card := by
  classical
  let candidates := univ.filter P
  obtain ⟨A,hA⟩ := hex
  have h : candidates.Nonempty := ⟨A, by simp [candidates,hA]⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image candidates Finset.card h
  exact ⟨B, (mem_filter.mp hB).2, fun C hC => hmax C (by simp [candidates,hC])⟩

/-- From the earliest boundary vertex, an open ear can always return
to S at a later vertex because deleting the first vertex leaves G connected. -/
lemma augment (hG : TwoConnected G) (hst : s ≠ t)
    (p : Partial G s t s S f) (hS : S ≠ univ) :
    ∃ A, S.card < A.card ∧ ∃ g, Partial G s t s A g := by
  classical
  have hout : Sᶜ.Nonempty := by
    obtain ⟨v,hv⟩ := not_forall.mp (mt eq_univ_of_forall hS)
    exact ⟨v, mem_compl.mpr hv⟩
  obtain ⟨i,hi,j,hj,_,hij⟩ := hG s Sᶜ (by simp [p.hi]) hout ⟨t, by simp [p.lo], hst.symm⟩
  let B := S.filter fun b => ∃ v ∉ S, G.Adj b v
  have hB : B.Nonempty := by
    refine ⟨j,mem_filter.mpr ⟨?_,i,mem_compl.mp hi,hij.symm⟩⟩
    simpa using hj
  obtain ⟨u,hu,hmin⟩ := exists_min_image B f hB
  obtain ⟨huS,x,hxS,hux⟩ := mem_filter.mp hu
  obtain ⟨R,pR,hmax⟩ := maximal_set (Frontier G s t u S f)
    ⟨_,frontier_first p huS hxS hux⟩
  have huR : u ∉ R := fun h => pR.outside u h huS
  have hother : ∃ v ∉ R, v ≠ u := by
    by_cases he : s = u
    · exact ⟨t,fun h => pR.outside t h p.lo,he ▸ hst.symm⟩
    · exact ⟨s,fun h => pR.outside s h p.hi,he⟩
  obtain ⟨a,ha,b,hb,hbu,hab⟩ := hG u R huR pR.nonempty hother
  have hbS : b ∈ S := by
    by_contra hout'
    have hle := hmax _ (frontier_step pR ha hb hout' hab)
    rw [card_insert_of_notMem hb] at hle
    omega
  have hlt : f u < f b := by
    have hle := hmin b (mem_filter.mpr ⟨hbS,a,pR.outside a ha,hab.symm⟩)
    exact lt_of_le_of_ne hle (fun he => hbu (p.inj _ hbS _ huS he.symm))
  obtain ⟨A,g,hSA,_,hg,hgap⟩ := pR.reach a ha
  have hlt' : S.card < A.card := by
    apply card_lt_card
    exact ⟨hSA,fun hsub => pR.outside a ha (hsub hg.tip)⟩
  exact ⟨A,hlt',g,finish hg (hSA hbS) hab (hgap b hbS hlt)⟩

end Numbering

open Numbering in
theorem exists_st_of_adj (h : TwoConnected G) (hst : G.Adj s t) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ i, i ≠ t → ∃ j, G.Adj i j ∧ f j < f i) ∧
      (∀ i, i ≠ s → ∃ j, G.Adj i j ∧ f i < f j) := by
  obtain ⟨S,⟨f,p⟩,hmax⟩ := maximal_set (fun S => ∃ f, Partial G s t s S f)
    ⟨_,start hst⟩
  have hS : S = univ := by
    by_contra hne
    obtain ⟨A,hlt,hA⟩ := augment h hst.ne p hne
    exact (not_le.mpr hlt) (hmax A hA)
  subst S
  refine ⟨f,fun i j => p.inj i (mem_univ _) j (mem_univ _),?_,?_⟩
  · intro i hi
    obtain ⟨j,_,hj⟩ := p.down i (mem_univ _) hi
    exact ⟨j,hj⟩
  · intro i hi
    obtain ⟨j,_,hj⟩ := p.up i (mem_univ _) hi hi
    exact ⟨j,hj⟩

theorem exists_st (hn : 4 ≤ Fintype.card V) (h : TwoConnected G) :
    ∃ (s t : V) (f : V → ℕ), s ≠ t ∧ Function.Injective f ∧
      (∀ i, i ≠ t → ∃ j, G.Adj i j ∧ f j < f i) ∧
      (∀ i, i ≠ s → ∃ j, G.Adj i j ∧ f i < f j) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r,i,hri⟩ := exists_pair_ne V
  obtain ⟨j,hjr,hji⟩ := third_vertex (by omega) hri
  obtain ⟨s,_,t,_,_,hst⟩ := h r {i} (by simpa using hri) (singleton_nonempty _)
    ⟨j, by simpa using hji, hjr⟩
  obtain ⟨f,hf⟩ := exists_st_of_adj h hst
  exact ⟨s,t,f,hst.ne,hf⟩

end Gap
