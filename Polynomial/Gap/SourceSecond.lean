import Gap.SourcePrice
import Gap.SourceProgram

/-!
# A second outgoing site with one internal successor

If a has at least one incoming and exactly one outgoing internal edge, pair its outgoing
edge with its exterior exit. The incoming edge still certifies the stem
via the rest of the internal graph. The first exit at p is reserved.
-/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Terminal Circle.Stem Slots
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D}

structure Second (L : Exterior X V D) (A B : E → V) (p c a : V) (d : D) :
    Prop extends Exit L a d where
  sink : a ≠ p
  source : a ≠ c
  degree : (inc A B a).card ≤ 2 ∨ (exits A a).card = 1

def extra (A : E → V) (a : V) (d : D) (i : X ⊕ V) (e : D ⊕ E) : Bool :=
  if i = inr a ∧ e = inl d then true else marked A i e

def twoPairs (A : E → V) (a : V) : Finset (X ⊕ V) := insert (inr a) (pairs A)

omit [Fintype X] [Fintype V] in
theorem Second.unique (ha : Second L A B p c a d) (h : Plan G c p A B f) :
    (exits A a).card = 1 := by
  obtain ⟨e,he⟩ := h.up a ha.source ha.sink
  have ht : (exits A a).card < (inc A B a).card := by
    apply card_lt_card
    refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hj).2⟩,?_⟩
    intro hsub
    exact h.loopless _ ((mem_filter.mp (hsub (mem_filter.mpr
      ⟨mem_univ _,Or.inr he⟩))).2.trans he.symm)
  obtain ⟨i,hi⟩ := h.down a ha.sink
  have := card_pos.mpr (show (exits A a).Nonempty from
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  rcases ha.degree with hdeg|ho
  · omega
  exact ho

omit [Fintype X] [Fintype D] [Fintype V] [Fintype E] in
private theorem unchanged {i : X ⊕ V} (hi : i ≠ inr a) :
    extra A a d i = marked A i := by funext e; simp [extra,hi]

omit [Fintype X] in
theorem Second.count (ha : Second L A B p c a d) (h : Plan G c p A B f) :
    ∀ i ∈ twoPairs (X:=X) A a,
      ((inc (L.tail A) (L.head B) i).filter fun e => extra A a d i e).card = 2 := by
  intro i hi
  by_cases hi' : i = inr a
  · subst i
    have hd : inl d ∈ inc (L.tail A) (L.head B) (inr a) := by
      have ht := (mem_filter.mp ha.incident).2
      have := ha.site
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [Exterior.tail,Exterior.head,Sum.elim_inl,Exterior.attach]
      split_ifs <;> grind
    have he : (inc (L.tail A) (L.head B) (inr a)).filter (fun e => extra (X:=X) A a d (inr a) e) =
        insert (inl d) ((inc (L.tail A) (L.head B) (inr a)).filter (fun e =>
          marked (X:=X) A (inr a) e)) := by
      ext e
      rw [mem_filter,mem_insert,mem_filter]
      unfold extra
      split <;> grind
    rw [he,marked_set,card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inr_injective,
      ha.unique h]
  rw [unchanged hi']
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_insert.mp hi).resolve_left hi')
  rw [marked_set,card_image_of_injective _ Sum.inr_injective]
  exact (mem_filter.mp hv).2

theorem Second.safe (ha : Second L A B p c a d) (h : Plan G c p A B f) (hc : L.Effective c) :
    ∀ i ∈ twoPairs (X:=X) A a, Safe (L.tail A) (L.head B) i (extra A a d i) := by
  intro i hi
  by_cases hi' : i = inr a
  · subst i
    obtain ⟨e,he⟩ := h.down a ha.sink
    obtain ⟨j,hj⟩ := h.up a ha.source ha.sink
    have ht : A j ≠ a := fun h' => h.loopless _ (h'.trans hj.symm)
    exact ⟨inr e,inr j,inr (B e),inr (A j),by simp [extra,marked,he],
      by simp [extra,marked,ht],Or.inl ⟨congrArg inr he,rfl⟩,Or.inr ⟨congrArg inr hj,rfl⟩,
      h.inside L a _ _ (fun h' => h.loopless _ (he.trans h'.symm)) ht⟩
  rw [unchanged hi']
  exact h.split_safe hc _ ((mem_insert.mp hi).resolve_left hi')

omit [Fintype X] [Fintype V] in
theorem Second.reserve (ha : Second L A B p c a d) (h : Plan G c p A B f)
    (R : E → Bool) (hcov : ∀ i, i ≠ p → Covered (aug A p) (aug B c) (aug R false) i) :
    ∃ e, A e = a ∧ R e = true := by
  rcases hcov a ha.sink with ⟨j,hj,hr⟩|⟨_,he⟩
  · cases j with
    | none => contradiction
    | some j => exact ⟨j,(mem_filter.mp hj).2,hr⟩
  rw [card_exits _ _ _ ha.sink,ha.unique h] at he
  contradiction

def release (R : E → Bool) (A : E → V) (a : V) (e : E) := if A e = a then false else R e

omit [Fintype X] [Fintype V] in
theorem Second.discount (ha : Second L A B p c a d) (h : Plan G c p A B f)
    (R : E → Bool) (hcov : ∀ i, i ≠ p → Covered (aug A p) (aug B c) (aug R false) i) :
    (∑ e, price (release R A a) e) + 2 ≤ ∑ e, price R e := by
  obtain ⟨e,he,hr⟩ := ha.reserve h R hcov
  have ht : (∑ j, (price (release R A a) j + if j = e then 2 else 0)) ≤ ∑ j, price R j := by
    apply sum_le_sum
    intro j _
    by_cases hj : j = e
    · subst j; norm_num [price,release,he,hr]
    unfold price release
    split_ifs <;> grind
  simpa [sum_add_distrib] using ht

omit [Fintype X] in
theorem Second.usable (_ha : Second L A B p c a d) (h : Plan G c p A B f)
    (R : E → Bool) (hcov : ∀ i, i ≠ p → Covered (aug A p) (aug B c) (aug R false) i)
    (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (twoPairs A a) (extra A a d) C)
    (i : V) (hi : i ≠ p) (ht : i = a → C (inl d) = false) :
    ∃ e, A e = i ∧ 0 < copies (release R A a) (C ∘ inr) e := by
  have hm : inr i ∈ twoPairs (X:=X) A a ∨
      (i ≠ a ∧ ∃ e, A e = i ∧ R e = true) := by
    by_cases he : i = a
    · left; simp [twoPairs,he]
    rcases hcov i hi with ⟨j,hj,hr⟩|⟨_,hj⟩
    · cases j with
      | none => contradiction
      | some j => exact Or.inr ⟨he,j,(mem_filter.mp hj).2,hr⟩
    rw [card_exits _ _ _ hi] at hj
    exact Or.inl (mem_insert_of_mem (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,le_antisymm (h.at_most_two i hi) hj⟩,rfl⟩))
  rcases hm with hm|⟨he,j,hj,hr⟩
  · obtain ⟨j,_,hx,hy⟩ := (hg _).2.2 hm
    cases j with
    | inl j =>
      simp [extra,marked] at hx
      grind
    | inr j =>
      simp [extra,marked] at hx
      exact ⟨j,hx,by simp [copies,hy]⟩
  exact ⟨j,hj,by cases hj' : C (inr j) <;> simp [copies,release,hj,he,hr,hj']⟩

/-- Every component meets p or a used exterior edge at a. -/
structure TwoOutcome (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d : D)
    (C : D → Bool) (m : V → V → ℕ) : Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  connected : ∀ S : Finset V, S.Nonempty → p ∉ S → (a ∈ S → C d = false) → 0 < cut m S
  parity : ∀ i, Even (deg m i + L.load C i)
  external : ∀ x, Even (chosen L.a L.b C x)
  saturation : ∀ x, x ≠ L.z → (inc L.a L.b x).card = 3 → chosen L.a L.b C x = 2

theorem Second.realize (ha : Second L A B p c a d) (h : Plan G c p A B f)
    (R : E → Bool) (hcov : ∀ i, i ≠ p → Covered (aug A p) (aug B c) (aug R false) i)
    (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (twoPairs A a) (extra A a d) C) :
    TwoOutcome G L p a d (C ∘ inl) (matrix A B (copies (release R A a) (C ∘ inr))) := by
  refine ⟨matrix_symm _ _ _,?_,?_,?_,L.project A B C (fun i => (hg i).1),?_⟩
  · intro i j hn
    unfold matrix
    apply sum_eq_zero
    intro e _
    have := h.host e
    have := (h.host e).symm
    split_ifs <;> grind
  · intro S hS hp ht
    obtain ⟨i,hi,hmin⟩ := exists_min_image S f hS
    obtain ⟨e,rfl,he⟩ := ha.usable h R hcov C hg i (ne_of_mem_of_not_mem hi hp)
      (fun he => ht (he ▸ hi))
    have hb : B e ∉ S := fun hb => (h.desc e).not_ge (hmin _ hb)
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨_,hi,sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨_,mem_compl.mpr hb,matrix_uses _ _ _ e he⟩⟩
  · intro i
    have he := (hg (inr i)).1
    rw [L.inside,Nat.even_add] at he
    rw [matrix_degree _ _ _ h.loopless,Nat.even_add,copies_parity]
    exact he.symm
  intro x hx hdeg
  have hdeg' : (inc (L.tail A) (L.head B) (inl x)).card = 3 := by
    simpa [chosen,hdeg] using L.outside A B (fun _ => true) x hx
  rw [← L.outside A B C x hx]
  exact (hg _).2.1 (by simp [twoPairs,pairs]) hdeg'

def TwoLaw (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d e : D) : Prop :=
  Program L.a L.b L.z fun I _ w C =>
    ∃ M : I → V → V → ℕ,
    (∀ i, TwoOutcome G L p a d (C i) (M i)) ∧
    (∑ i, w i * (length (M i) + Circle.reserved (C i e) + (C i d).toNat)) ≤
      4 * (Fintype.card V : ℝ) / 3

theorem Second.network (ha : Second L A B p c a d) (h : Plan G c p A B f)
    (hc : L.Effective c) (e : D) : TwoLaw G L p a d e := by
  apply Program.install L A B (Uniform.reach h.connected) (twoPairs A a) (extra A a d)
    (by simp [twoPairs,pairs]) (h.expanded_loopless L) (h.expanded_safe L) (ha.safe h hc) (ha.count h)
  intro I inst w C _ h₂ h₃ h₄
  obtain ⟨R,hR,hcov⟩ := reserves A B c p h.loopless f h.desc h.source
    (fun i _ => h.degrees i) h.down h.up
  let U := fun i => C i ∘ (inr : E → D ⊕ E)
  let M := fun i => matrix A B (copies (release R A a) (U i))
  have hmean : (∑ i, w i * (3 * length (M i))) = ∑ j, price (release R A a) j := by
    simp only [M,matrix_length,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => mean_price w U h₂ (fun q => h₄ (inr q)) _ j
  refine ⟨M,
    fun i => ha.realize h R hcov _ (h₃ i),?_⟩
  have he := mean_reserved h₂ (h₄ (inl e))
  have hd : (∑ i, w i * ((C i (inl d)).toNat : ℝ)) = 2/3 := by
    refine Eq.trans ?_ (h₄ (inl d))
    exact sum_congr rfl fun i _ => by cases C i (inl d) <;> simp
  simp_rw [mul_left_comm (w _) 3,← mul_sum] at hmean he
  simp only [Function.comp_apply,mul_add,sum_add_distrib]
  linarith [ha.discount h R hcov]

/-- Section 10, the effective degree-two source case. One reserved
site p and one ordinary exit at a suffice. The sink p may be cubic. -/
theorem two_sites {e : D} (hg : TwoConnected G) (hd : Subcubic G)
    (hc : L.Effective c) (h₂ : (neigh G c).card = 2) (hₐ : (neigh G a).card = 2)
    (hcp : c ≠ p) (hac : a ≠ c) (hap : a ≠ p)
    (ha : Exit L a d) (_hp : Exit L p e) : TwoLaw G L p a d e := by
  obtain ⟨E,inst,A,B,f,hb,hadj,hf,hinc,_,hl,hu⟩ :=
    Terminal.orient hg hcp h₂ (fun i _ => hd i)
  have h : Plan G c p A B f :=
    ⟨hcp,hadj,hb,hf,(hinc c).trans h₂.le,fun i => (hinc i).trans (hd i),hl,hu⟩
  have h' : Second L A B p c a d := ⟨ha,hap,hac,.inl ((hinc a).trans hₐ.le)⟩
  exact h'.network h hc e

end Gap.Source
