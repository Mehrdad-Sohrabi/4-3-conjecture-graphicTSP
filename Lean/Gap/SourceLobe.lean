import Gap.SourceLost

/-! The physical graph on the minimum side. Exactly three vertices
have degree two after losing an incidence of the completed graph. All
other degree-two vertices are interiors of subdivisions. -/
noncomputable section
namespace Gap.Source.Minimal
open Finset Slots Shore Blocks
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p x : V} {S : Finset V}

def marks (G : SimpleGraph V) (p x : V) (S : Finset V) :=
  univ.filter fun i : ↥S => lost G p x S i.val = 1

theorem card_inter_add_card_inter_compl {W : Type} [Fintype W] [DecidableEq W] (A B : Finset W) :
    (A ∩ B).card + (A ∩ Bᶜ).card = A.card := by
  rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff]

variable (h : Minimal G p x S)
include h

theorem count (T : Finset ↥S) :
    (T ∩ marks G p x S).card = ∑ i ∈ T, lost G p x S i.val := by
  have he : T ∩ marks G p x S = T.filter (fun i => lost G p x S i.val = 1) := by
    ext; simp [marks]
  rw [he,card_filter]
  apply sum_congr rfl
  intro i _
  have := h.inside i.property
  split <;> omega

theorem three : (marks G p x S).card = 3 := by
  rw [← univ_inter (marks G p x S),h.count]
  rw [← h.total]
  simpa only [attach_eq_univ] using sum_attach S (lost G p x S)

theorem balance (i : ↥S) :
    (neigh (part G S) i).card + lost G p x S i.val =
      (neigh G i.val).card + if i.val = x then 1 else 0 := by
  have hp := ne_of_mem_of_not_mem i.property h.away
  rw [Leaf.neighbours]
  simp only [lost,outside,hp,h.away,false_and,not_false_eq_true,and_true,false_or,
    ← add_assoc,card_inter_add_card_inter_compl]

theorem degree (i : ↥S) (hc : Core G p x i.val) :
    (neigh (part G S) i).card + lost G p x S i.val = 3 := by
  rw [h.balance]
  by_cases hx : i.val = x
  · rw [hx,h.piece.right,ite_eq_left rfl]
  have hp := ne_of_mem_of_not_mem i.property h.away
  simpa [Core,hx,hp] using hc

theorem inner_cut (T : Finset ↥S) :
    capacity G p x (T.image Subtype.val) = d (part G S) T + (T ∩ marks G p x S).card := by
  let A := T.image Subtype.val
  have hs : A ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have hp : p ∉ A := fun hh => h.away (hs hh)
  have hu : Aᶜ = (S \ A) ∪ Sᶜ := by
    ext i; have := @hs i; simp; tauto
  have hd : Disjoint (S \ A) Sᶜ := disjoint_compl_right.mono_left sdiff_subset
  have hb : flow G A (S \ A) = d (part G S) T := by
    unfold flow d cut
    rw [sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro i _
    have he : S \ A = Tᶜ.image Subtype.val := by
      ext j
      by_cases hj : j ∈ S
      · let k : ↥S := ⟨j,hj⟩
        change k.val ∈ S \ T.image Subtype.val ↔ k.val ∈ Tᶜ.image Subtype.val
        simp [k.property]
      have hn (L : Finset ↥S) : j ∉ L.image Subtype.val := by
        intro he
        obtain ⟨k,_,rfl⟩ := mem_image.mp he
        exact hj k.property
      simp [hj,hn]
    rw [he,sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro j _
    simp only [m,part]
    rfl
  have he : (T ∩ marks G p x S).card =
      flow G A Sᶜ + if (p ∈ A ↔ x ∈ A) then 0 else 1 := by
    rw [h.count,show (∑ i ∈ T, lost G p x S i.val) =
      ∑ i ∈ A, lost G p x S i from (sum_image Subtype.val_injective.injOn).symm]
    have eq (i) (hi : i ∈ A) :
        lost G p x S i = (∑ j ∈ Sᶜ, m G i j) + if x = i then 1 else 0 := by
      simp [lost,outside_count,h.away,ne_of_mem_of_not_mem hi hp,eq_comm]
    rw [sum_congr rfl eq,sum_add_distrib]
    by_cases hx : x ∈ A <;> simp [flow,hp,hx]
  change flow G A Aᶜ + _ = _
  rw [hu,union_right G hd,hb,he,add_assoc]

theorem two : ConnectedOn (part G S) univ 2 := by
  have bound (T : Finset ↥S) (ht : T.Nonempty) :
      2 ≤ d (part G S) T ∨ 3 ≤ d (part G S) T + (T ∩ marks G p x S).card := by
    have hp : p ∉ T.image Subtype.val := by
      intro he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact h.away i.property
    have he := h.inner_cut T
    by_cases hm : (T ∩ marks G p x S).Nonempty
    · obtain ⟨i,hi⟩ := hm
      obtain ⟨ht,hm⟩ := mem_inter.mp hi
      right
      rw [← he]
      exact (h.piece.low _ (mem_image_of_mem Subtype.val ht)
        (h.core i.property (by rw [(mem_filter.mp hm).2];decide))
        p hp (.inl rfl))
    obtain ⟨i,hi⟩ := ht
    have := h.piece.base _ _ (mem_univ _) (mem_image_of_mem Subtype.val hi) p (mem_univ _) hp
    rw [not_nonempty_iff_eq_empty.mp hm,card_empty] at he
    unfold capacity at he
    omega
  intro T i _ hi j _ hj
  have ht := bound T ⟨i,hi⟩
  have hc := bound Tᶜ ⟨j,mem_compl.mpr hj⟩
  rw [Shore.flip] at hc
  have he := card_inter_add_card_inter_compl (marks G p x S) T
  rw [inter_comm,inter_comm (marks G p x S),h.three] at he
  omega

end Gap.Source.Minimal
