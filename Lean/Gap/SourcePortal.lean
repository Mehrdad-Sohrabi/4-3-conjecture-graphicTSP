import Gap.SourceTriple

/-! A simultaneous gate request on exactly three effective sites.
Inactive sites have even load in every parity realization. -/
noncomputable section
namespace Gap.Source.Triple
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {G : SimpleGraph V} {a b : E → V} {S : Finset V} {i j : E}
    {K : SimpleGraph ↥S} {T : Fin 3 → ↥S} {B : E → Bool}

def request (a b : E → V) (S : Finset V) (v : V) :=
  if Active a b S v then Missing.inner a b S v else ∅

omit [Fintype V] in
theorem bundle (a b : E → V) (S : Finset V) : Bundle (request a b S) a b := by
  intro v hv
  rw [request] at *
  split
  · next h => exact ⟨filter_subset _ _,h⟩
  next hn => simp [hn] at hv

def Pure (a b : E → V) (S : Finset V) (i : E) : Prop :=
  ∀ B : E → Bool, (∀ v, Even ((inc a b v).filter fun f => B f).card) →
    (B i = true ↔ Odd (marks a b S B (a i)))

omit [Fintype V] [DecidableEq E] in
theorem pure_of_unique (ho : i ∈ outgoing a b S)
    (hu : ∀ e ∈ inc a b (a i), e ∉ Missing.inner a b S (a i) → e = i) :
    Pure a b S i := by
  intro B he
  have hi : i ∉ Missing.inner a b S (a i) := fun h =>
    (mem_filter.mp ho).2.2 (mem_filter.mp h).2.2
  have haux : inc a b (a i) = insert i (Missing.inner a b S (a i)) := by
    ext f
    rw [mem_insert]
    refine ⟨fun hf => or_iff_not_imp_right.mpr (hu f hf),?_⟩
    rintro (rfl|hh)
    · exact mem_filter.mpr ⟨mem_univ _,.inl rfl⟩
    exact (mem_filter.mp hh).1
  have := he (a i)
  rw [haux,card_filter,sum_insert hi,← card_filter,Nat.even_iff] at this
  rw [marks,Nat.odd_iff]
  cases h : B i <;> simp [h] at this ⊢ <;> omega

theorem inactive (hl : ∀ e, a e ≠ b e) (hb : ∀ v, Even ((inc a b v).filter fun f => B f).card)
    (ha : ∀ v : ↥S, Active a b S v.val ↔ ∃ k, T k = v)
    {v : V} (hv : ∀ k, (T k).val ≠ v) : Even (marks a b S B v) := by
  by_cases hs : v ∈ S
  · apply no_split_even hl hb (filter_subset _ _)
    intro hh
    obtain ⟨k,hk⟩ := (ha ⟨v,hs⟩).mp hh
    exact hv k (congrArg Subtype.val hk)
  have he : Missing.inner a b S v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    simp only [Missing.inner,inc,mem_filter] at hf
    grind
  simp [marks,he]

theorem even3 (hl : ∀ e, a e ≠ b e) (hb : ∀ v, Even ((inc a b v).filter fun f => B f).card)
    (ha : ∀ v : ↥S, Active a b S v.val ↔ ∃ k, T k = v) (ht : Function.Injective T) :
    Even (∑ k, marks a b S B (T k).val) := by
  let f := fun k => (T k).val
  have hf : Function.Injective f := Subtype.val_injective.comp ht
  have hh := even_total (S:=S) (B:=B) hl
  rw [← sum_add_sum_compl (univ.image f),sum_image hf.injOn,Nat.even_add] at hh
  apply hh.mpr
  refine even_sum _ fun v hv => inactive hl hb ha ?_
  exact fun k hk => mem_compl.mp hv (mem_image.mpr ⟨k,mem_univ _,hk⟩)

omit [Fintype V] in
theorem charged {w : I → ℝ} {C : I → E → Bool} (he : Equipped (request a b S) S w C)
    (ha : ∀ v : ↥S, Active a b S v.val ↔ ∃ k, T k = v) (k : Fin 3) :
    (∑ i, if Odd (marks a b S (C i) (T k).val) then w i else 0) = 2/3 := by
  have hv := (ha (T k)).mpr ⟨k,rfl⟩
  have hn : (Missing.inner a b S (T k).val).Nonempty := by
    obtain ⟨e,_,_,_,hh,_⟩ := hv
    exact ⟨e,of_decide_eq_true hh⟩
  have hm := he.2 _ (T k).property
  simp only [request,hv,ite_true] at hm
  simpa [marks,flag] using! hm hn

theorem compatible (hl : ∀ e, a e ≠ b e)
    (hb : ∀ v, Even ((inc a b v).filter fun f => B f).card)
    (ha : ∀ v : ↥S, Active a b S v.val ↔ ∃ k, T k = v) (ht : Function.Injective T)
    {k : Fin 3} (hm : ∀ j, Odd (marks a b S B (T j).val) ↔ j ≠ k) (v : ↥S) :
    Odd (marks a b S B v.val) ↔ Odd ((link T).load (bit k) v) := by
  by_cases hv : ∃ j, T j = v
  · obtain ⟨j,rfl⟩ := hv
    rw [hm,load_site ht]
    by_cases hh : j = k <;> norm_num [bit,hh]
  push Not at hv
  have hh := inactive hl hb ha (v:=v.val) (fun j e => hv j (Subtype.ext e))
  rw [load_else _ hv]
  simp [Nat.not_odd_iff_even.mpr hh]

end Gap.Source.Triple
