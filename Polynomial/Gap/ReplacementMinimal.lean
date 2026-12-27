import Gap.ReplacementCut

/-!
# A minimal two-edge shore is internally nonseparable

Minimality is tested on the original, subdivided graph. A smaller shore
must separate two of the cubic vertices in the chosen shore. This allows
subdivision vertices that do not count towards the kernel order.
-/
noncomputable section
namespace Gap.Replacement
open Finset Sum Slots
open scoped Classical
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {a b s t : V} {u v x : W} {K : SimpleGraph (V ⊕ W)} {S : Finset W}

/-- The two possible crossing edges need not be distinct. -/
def Narrow {X : Type} (G : SimpleGraph X) (A : Finset X) : Prop :=
  ∃ p q r z, ∀ i ∈ A, ∀ j ∉ A, G.Adj i j →
    (i = p ∧ j = q) ∨ (i = r ∧ j = z)

def Minimal (K : SimpleGraph (V ⊕ W)) : Prop :=
  ∀ S : Finset W,
    (∃ i ∈ S, (neigh K (inr i)).card = 3) →
    (∃ j ∉ S, (neigh K (inr j)).card = 3) →
    ¬ Narrow K (S.image inr)

def Away (K : SimpleGraph (V ⊕ W)) (x : W) (S : Finset W) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, K.Adj (inr i) (inr j) → j = x

omit [Fintype V] [Fintype W] in
/-- Each new component after deleting an inner vertex contains one
of the two boundary sites. -/
private theorem outlet (h : Cut K a b u v) (hk : TwoConnected K) (hs : S.Nonempty)
    (hx : x ∉ S) (ha : Away K x S) : u ∈ S ∨ v ∈ S := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨w,hw,j,hj,hjx,he⟩ := hk (inr x) (S.image inr) (by simpa)
    ⟨inr i,by simpa⟩ ⟨inl a,by simp,by simp⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  cases j with
  | inr j => exact (hjx (congrArg inr (ha _ hz j (by simpa using hj) he))).elim
  | inl j =>
    have := h.only j z he.symm
    grind

omit [Fintype V] in
private theorem narrow_of_single (h : Cut K a b u v) (ha : Away K x S)
    (hsep : u ∈ S ↔ v ∉ S) (hsmall : (neigh (K.comap inr) x ∩ S).card ≤ 1) :
    Narrow K (S.image inr) := by
  let A := neigh (K.comap inr) x ∩ S
  have hsingle : ∃ i, ∀ j ∈ A, j = i := by
    by_cases ha : A.Nonempty
    · obtain ⟨i,hi⟩ := ha
      exact ⟨i,fun j hj => card_le_one.mp hsmall _ hj _ hi⟩
    exact ⟨x,fun j hj => (ha ⟨j,hj⟩).elim⟩
  obtain ⟨i,hi⟩ := hsingle
  refine ⟨inr i,inr x,if u ∈ S then inr u else inr v,if u ∈ S then inl a else inl b,?_⟩
  intro j hj k hk he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
  cases k with
  | inr k =>
    have hk' := ha w hw k (by simpa using hk) he
    subst k
    have hw' := hi w (mem_inter.mpr ⟨mem_neigh.mpr he.symm,hw⟩)
    exact Or.inl ⟨congrArg inr hw',rfl⟩
  | inl k =>
    have ht := h.only k w he.symm
    right
    split <;> grind

private theorem two_exits (h : Cut K a b u v) (hm : Minimal K)
    (hu : (neigh K (inr u)).card = 3) (hv : (neigh K (inr v)).card = 3)
    (ha : Away K x S) (hsep : u ∈ S ↔ v ∉ S) :
    2 ≤ (neigh (K.comap inr) x ∩ S).card := by
  by_contra! ht
  have hs := narrow_of_single h ha hsep (by omega)
  by_cases hi : u ∈ S
  · exact hm S ⟨u,hi,hu⟩ ⟨v,hsep.mp hi,hv⟩ hs
  exact hm S ⟨v,by tauto,hv⟩ ⟨u,hi,hu⟩ hs

omit [DecidableEq V] [DecidableEq W] in
theorem inner_subcubic (hd : Subcubic K) : Subcubic (K.comap inr) := by
  intro i
  apply le_trans _ (hd (inr i))
  apply card_le_card_of_injOn (inr : W → V ⊕ W)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  exact Sum.inr_injective.injOn

/-- If a vertex separates the inner shore, the two resulting sides
each have at least two edges to it. This exceeds the degree bound. -/
theorem Cut.inner_connected (h : Cut K a b u v) (hk : TwoConnected K) (hd : Subcubic K)
    (hm : Minimal K) (hu : (neigh K (inr u)).card = 3) (hv : (neigh K (inr v)).card = 3) :
    TwoConnected (K.comap inr) := by
  intro x S hx hs ho
  by_contra! hno
  let T := Sᶜ.erase x
  have ht (i : W) : i ∈ T ↔ i ≠ x ∧ i ∉ S := by simp [T]
  obtain ⟨j,hj,hjx⟩ := ho
  have hn : T.Nonempty := ⟨j,(ht j).mpr ⟨hjx,hj⟩⟩
  have hA : Away K x S := by
    intro i hi j hj he
    exact by_contra fun h => hno i hi j hj h he
  have hB : Away K x T := by
    intro i hi j hj he
    by_contra h'
    have hji := (ht i).mp hi
    exact hno j (by_contra fun hh => hj ((ht _).mpr ⟨h',hh⟩)) i hji.2 hji.1 he.symm
  have hS := outlet h hk hs hx hA
  have hT := outlet h hk hn (by simp [ht]) hB
  have hsu := two_exits h hm hu hv hA (by grind)
  have htu := two_exits h hm hu hv hB (by grind)
  let A := neigh (K.comap inr) x
  have hdis : Disjoint (A ∩ S) (A ∩ T) := disjoint_left.mpr fun i hi hi' =>
    ((ht _).mp (mem_inter.mp hi').2).2 (mem_inter.mp hi).2
  have hle : ((A ∩ S) ∪ (A ∩ T)).card ≤ 3 := (card_le_card
    (union_subset inter_subset_left inter_subset_left)).trans (inner_subcubic hd x)
  rw [card_union_of_disjoint hdis] at hle
  change 2 ≤ (A ∩ S).card at hsu
  change 2 ≤ (A ∩ T).card at htu
  omega

/-- The strict estimate follows from a long terminal path in a minimal
two-edge shore of a subcubic graph. -/
theorem minimal_long_path (h : Cut K a b u v) (hk : TwoConnected K) (hd : Subcubic K)
    (hm : Minimal K) (hu : (neigh K (inr u)).card = 3) (hv : (neigh K (inr v)).card = 3)
    (hst : s ≠ t) (hs : (neigh K (inl s)).card ≤ 2)
    (p : (K.comap inr).Walk u v) (hp : p.IsPath)
    (hlong : 2 * Fintype.card W < 3 * p.length) :
    ∃ c o, Tour K c ∧ OpenTour K (inl s) (inl t) o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card (V ⊕ W) : ℝ) - 6 :=
  cut_long_path h hk hst hd hs (h.inner_connected hk hd hm hu hv) p hp hlong

/-- Each undirected cut edge is counted once by orienting it outwards. -/
def crossing {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) (S : Finset X) : Finset (X × X) :=
  univ.filter fun e => e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2

private theorem narrow_of_card {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    {A : Finset X} (x : X) (hc : (crossing G A).card ≤ 2) : Narrow G A := by
  have sub : ∃ e d, crossing G A ⊆ ({e,d} : Finset (X × X)) := by
    by_cases ht : (crossing G A).card = 2
    · obtain ⟨e,d,_,he⟩ := card_eq_two.mp ht
      exact ⟨e,d,he.subset⟩
    by_cases hn : (crossing G A).Nonempty
    · obtain ⟨e,he⟩ := hn
      have hh : (crossing G A).card ≤ 1 := by omega
      exact ⟨e,e,fun d hd => mem_insert.mpr (Or.inl (card_le_one.mp hh d hd e he))⟩
    exact ⟨(x,x),(x,x),fun i hi => (hn ⟨_,hi⟩).elim⟩
  obtain ⟨⟨p,q⟩,⟨r,z⟩,he⟩ := sub
  refine ⟨p,q,r,z,?_⟩
  intro i hi j hj hadj
  have ht : (i,j) ∈ crossing G A := mem_filter.mpr ⟨mem_univ _,hi,hj,hadj⟩
  simpa using he ht

private theorem boundary_size (h : Cut K a b u v) (hm : Minimal K)
    (hi : ∃ i ∈ S, (neigh K (inr i)).card = 3)
    (hj : ∃ j ∉ S, (neigh K (inr j)).card = 3) :
    3 ≤ (crossing (K.comap inr) S).card +
      (if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0) := by
  let f : W × W → (V ⊕ W) × (V ⊕ W) := fun e => (inr e.1, inr e.2)
  let A := (crossing (K.comap inr) S).image f
  let B := if u ∈ S then ({(inr u,inl a)} : Finset ((V ⊕ W) × (V ⊕ W))) else ∅
  let C := if v ∈ S then ({(inr v,inl b)} : Finset ((V ⊕ W) × (V ⊕ W))) else ∅
  have hB : B.card = if u ∈ S then 1 else 0 := by unfold B; split <;> simp
  have hC : C.card = if v ∈ S then 1 else 0 := by unfold C; split <;> simp
  have sub : crossing K (S.image inr) ⊆ A ∪ B ∪ C := by
    rintro ⟨i,j⟩ ht
    obtain ⟨hi,hj,he⟩ := (mem_filter.mp ht).2
    change i ∈ S.image inr at hi
    obtain ⟨i,hinside,rfl⟩ := mem_image.mp hi
    cases j with
    | inl j =>
      rcases h.only j i he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ (mem_union_right _ (by simp [B,hinside]))
      · exact mem_union_right _ (by simp [C,hinside])
    | inr j =>
      have hn : j ∉ S := by simpa using hj
      refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(i,j),?_,rfl⟩))
      exact mem_filter.mpr ⟨mem_univ _,hinside,hn,he⟩
  have ht : 3 ≤ (crossing K (S.image inr)).card :=
    Nat.le_of_not_lt fun hh => hm S hi hj (narrow_of_card (inl a) (by omega))
  rw [← hB,← hC]
  exact ht.trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right card_image_le _)) _)))

/-- Every cut separating two cubic vertices has at least three labels
after the inner dummy is added. This is the kernel connectivity
condition stated directly on the subdivided graph. -/
theorem Cut.kernel (h : Cut K a b u v) (hm : Minimal K)
    (hi : ∃ i ∈ S, (neigh K (inr i)).card = 3)
    (hj : ∃ j ∉ S, (neigh K (inr j)).card = 3) :
    3 ≤ (crossing (K.comap inr) S).card + (if (u ∈ S ↔ v ∈ S) then 0 else 1) := by
  have h₁ := boundary_size h hm hi hj
  have h₂ := boundary_size (S:=Sᶜ) h hm (by simpa using hj) (by simpa using hi)
  have h₃ : (crossing (K.comap inr) Sᶜ).card ≤ (crossing (K.comap inr) S).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨x,y⟩ ht
      simp only [mem_coe,crossing,mem_filter,mem_univ,true_and,mem_compl,not_not,
        Prod.fst_swap,Prod.snd_swap] at ht ⊢
      exact ⟨ht.2.1,ht.1,ht.2.2.symm⟩
    exact Prod.swap_injective.injOn
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [hu,hv] at h₁ h₂ ⊢ <;> omega

end Gap.Replacement
