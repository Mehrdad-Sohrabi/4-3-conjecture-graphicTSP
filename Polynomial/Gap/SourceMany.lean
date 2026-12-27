import Gap.SourceAlternatives

/-!
# Several sources and one ordinary exit

For each vertex with two outgoing edges an incoming incidence or an
external connection certifies its split. The price argument needs only
the outgoing counts, so the sources can be independently prescribed.
-/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Links Terminal Circle.Stem Slots
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D}

structure Many (G : SimpleGraph V) (L : Exterior X V D) (p a : V)
    (A B : E → V) (f : V → ℕ) : Prop where
  distinct : a ≠ p
  host : ∀ e, G.Adj (A e) (B e)
  safe : noBridge A B
  desc : ∀ e, f (B e) < f (A e)
  degrees : ∀ i, (inc A B i).card ≤ 3
  down : ∀ i, i ≠ p → ∃ e, A e = i
  up : ∀ i, i ≠ p → (∃ e, B e = i) ∨ ((inc A B i).card ≤ 2 ∧ L.Effective i)
  second : (∃ e, B e = a) ∧ (exits A a).card = 1

namespace Many
variable (h : Many G L p a A B f)
include h
omit [Fintype X] [Fintype D] [Fintype V] in
theorem loopless (e : E) : A e ≠ B e := (h.host e).ne

omit [Fintype X] [Fintype D] [Fintype V] in
theorem connected : (Separation.graph (Ends.mk A B)).Connected := by
  have : Nonempty V := ⟨p⟩
  have hr (i : V) : (Separation.graph (Ends.mk A B)).Reachable i p := by
    induction i using WellFounded.induction (measure f).wf with
    | h i ih =>
      by_cases hip : i = p
      · subst i; exact .rfl
      obtain ⟨e,rfl⟩ := h.down i hip
      exact (Separation.adj (L:=⟨A,B⟩) h.loopless e).reachable.trans (ih _ (h.desc e))
  exact ⟨fun i j => (hr i).trans (hr j).symm⟩

omit [Fintype X] [Fintype D] in
theorem nonsep : Separation.Nonseparable (Ends.mk A B) :=
  Separation.of_subcubic h.loopless h.connected h.safe h.degrees

omit [Fintype X] [Fintype D] [Fintype V] in
theorem at_most_two (i : V) (hi : i ≠ p) : (exits A i).card ≤ 2 := by
  have hs : exits A i ⊆ inc A B i := fun e he =>
    mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp he).2⟩
  rcases h.up i hi with ⟨e,he⟩|⟨h₂,_⟩
  case inr => exact (card_le_card hs).trans h₂
  have ht : (exits A i).card < (inc A B i).card := by
    refine card_lt_card ⟨hs,?_⟩
    intro hsub
    exact h.loopless e ((mem_filter.mp (hsub (mem_filter.mpr
      ⟨mem_univ _,Or.inr he⟩))).2.trans he.symm)
  have := h.degrees i
  omega

omit [Fintype X] [Fintype D] in
theorem sink : exits A p = ∅ := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ f ⟨p,mem_univ _⟩
  have he : i = p := by
    by_contra hn
    obtain ⟨e,rfl⟩ := h.down i hn
    exact (h.desc e).not_ge (hi _ (mem_univ _))
  subst i
  apply eq_empty_of_forall_notMem
  intro e he
  have ht := h.desc e
  rw [(mem_filter.mp he).2] at ht
  exact ht.not_ge (hi _ (mem_univ _))

omit [Fintype V] [Fintype X] [Fintype D] in
theorem expanded_loopless :
    ∀ e, L.tail A e ≠ L.head B e := by
  rintro (e|e)
  · have := L.loopless e
    simp only [Exterior.tail,Exterior.head,Sum.elim_inl,Exterior.attach]
    split_ifs <;> grind
  exact fun he => h.loopless _ (inr.inj he)

omit [Fintype D] in
theorem expanded_safe : noBridge (L.tail A) (L.head B) := by
  intro S e he he'
  let T := univ.filter fun i : V => (inr i : X ⊕ V) ∈ S
  have ht (i) : i ∈ T ↔ (inr i : X ⊕ V) ∈ S := by simp [T]
  cases e with
  | inr d =>
    obtain ⟨j,hj,hj'⟩ := h.safe T d ((ht _).mpr he) (fun h => he' ((ht _).mp h))
    exact ⟨inr j,fun h => hj (inr.inj h),by simpa only [ht,Exterior.tail,Exterior.head,Sum.elim_inr] using hj'⟩
  | inl d =>
    by_cases hex : ∃ j, (A j ∈ T ↔ B j ∉ T)
    · obtain ⟨j,hj⟩ := hex
      exact ⟨inr j,by simp,by simpa only [ht,Exterior.tail,Exterior.head,Sum.elim_inr] using hj⟩
    have same (i : V) : i ∈ T ↔ p ∈ T := by
      induction i using WellFounded.induction (measure f).wf with
      | h i ih =>
        by_cases hi : i = p
        · rw [hi]
        obtain ⟨j,rfl⟩ := h.down i hi
        have ha : A j ∈ T ↔ B j ∈ T := by by_contra he; exact hex ⟨j,by tauto⟩
        exact ha.trans (ih _ (h.desc j))
    let R := univ.filter fun i => (if i = L.z then inr p else inl i) ∈ S
    have old (a : D → X) (j : D) : L.attach a j ∈ S ↔ a j ∈ R := by
      simp only [R,mem_filter,mem_univ,true_and,Exterior.attach]
      split
      · simpa only [ht] using same (L.site j)
      · rfl
    obtain ⟨j,hj,hj'⟩ := L.safe R d ((old _ _).mp he) (fun h => he' ((old _ _).mpr h))
    refine ⟨inl j,fun h => hj (inl.inj h),?_⟩
    change L.attach L.a j ∈ S ↔ L.attach L.b j ∉ S
    rwa [old,old]

omit [Fintype X] [Fintype D] in
theorem inside (i j k : V) (hj : j ≠ i) (hk : k ≠ i) :
    Outside (L.tail A) (L.head B) (inr i) (inr j) (inr k) := by
  intro S hS
  apply Separation.two_iff.mp h.nonsep.noCut i (fun x => inr x ∈ S) _ j k hj hk
  intro e ha hb
  exact hS (inr e) (fun h => ha (inr.inj h)) (fun h => hb (inr.inj h))

omit [Fintype D] in
private theorem at_source {c : V} (hc : L.Effective c) (e : E) (he : A e = c) :
    Safe (L.tail A) (L.head B) (inr c) (marked (X:=X) A (inr c)) := by
  obtain ⟨d,g,x,y,hd,hg,hx,hy,ho⟩ := hc
  have touch (d : D) (x : X) (ht : Touch L.a L.b L.z d x) :
      Touch (L.tail A) (L.head B) (inr (L.site d)) (inl d) (inl x) := by
    have := L.loopless d
    unfold Touch at ht
    simp only [Exterior.tail,Exterior.head,Sum.elim_inl,Touch,Exterior.attach]
    split_ifs <;> grind
  have hxd := touch d x hx
  rw [hd] at hxd
  refine ⟨inr e,inl d,inr (B e),inl x,by simp [marked,he],rfl,Or.inl ⟨congrArg inr he,rfl⟩,
    hxd,?_⟩
  intro S hS
  have h₁ := h.inside c (B e) (L.site g) (fun h' => h.loopless e (he.trans h'.symm)) hg S hS
  have h₂ : inr (L.site g) ∈ S ↔ inl y ∈ S := by
    rcases touch g y hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa only [h₁,h₂] using hS (inl g) (by rw [h₁];simpa) (by rw [h₂];simp)
    · simpa only [h₁,h₂] using (hS (inl g) (by rw [h₂];simp) (by rw [h₁];simpa)).symm
  have h₃ : inl x ∈ S ↔ inl y ∈ S := by
    let R := univ.filter fun j : X => inl j ∈ S
    have ht (j : X) : j ∈ R ↔ inl j ∈ S := by simp [R]
    rw [← ht,← ht]
    apply ho
    intro l ha hb
    rw [ht,ht]
    simpa [Exterior.tail,Exterior.head,Exterior.attach,ha,hb] using
      hS (inl l) (by simp [Exterior.tail,Exterior.attach,ha])
        (by simp [Exterior.head,Exterior.attach,hb])
  exact h₁.trans (h₂.trans h₃.symm)

omit [Fintype D] in
theorem split_safe :
    ∀ i ∈ pairs (X:=X) A, Safe (L.tail A) (L.head B) i (marked A i) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hd := (mem_filter.mp hi).2
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (exits A i).card by omega)
  have he' := (mem_filter.mp he).2
  have hip : i ≠ p := by rintro rfl; rw [h.sink,card_empty] at hd; contradiction
  rcases h.up i hip with ⟨d,hd'⟩|⟨_,heff⟩
  case inr => exact h.at_source heff e he'
  have ht : A d ≠ i := fun h' => h.loopless _ (h'.trans hd'.symm)
  exact ⟨inr e,inr d,inr (B e),inr (A d),by simp [marked,he'],by simp [marked,ht],
    Or.inl ⟨congrArg inr he',rfl⟩,Or.inr ⟨congrArg inr hd',rfl⟩,
    h.inside i _ _ (fun h' => h.loopless _ (he'.trans h'.symm)) ht⟩

omit [Fintype X] in
theorem count (ha : Exit L a d) :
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
      h.second.2]
  rw [show extra (X:=X) A a d i = marked A i by funext e; simp [extra,hi']]
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_insert.mp hi).resolve_left hi')
  rw [marked_set,card_image_of_injective _ Sum.inr_injective]
  exact (mem_filter.mp hv).2

theorem safe_pairs (_ha : Exit L a d) :
    ∀ i ∈ twoPairs (X:=X) A a, Safe (L.tail A) (L.head B) i (extra A a d i) := by
  intro i hi
  by_cases hi' : i = inr a
  · subst i
    obtain ⟨e,he⟩ := h.down a h.distinct
    obtain ⟨j,hj⟩ := h.second.1
    have ht : A j ≠ a := fun h' => h.loopless _ (h'.trans hj.symm)
    exact ⟨inr e,inr j,inr (B e),inr (A j),by simp [extra,marked,he],
      by simp [extra,marked,ht],Or.inl ⟨congrArg inr he,rfl⟩,Or.inr ⟨congrArg inr hj,rfl⟩,
      h.inside a _ _ (fun h' => h.loopless _ (he.trans h'.symm)) ht⟩
  rw [show extra (X:=X) A a d i = marked A i by funext e; simp [extra,hi']]
  exact h.split_safe _ ((mem_insert.mp hi).resolve_left hi')

end Many
end Gap.Source
