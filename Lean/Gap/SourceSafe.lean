import Gap.SourceLocal

/-! At a cubic exit with two contacts in one component, a contact
with a cubic endpoint can be removed unless that component contains
a two-edge shore. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

open Shore Lines
variable {H : SimpleGraph V} {U Y T S F : Finset V} {u v : V}

theorem Slice.mono_cut (h : Slice G p a Y) (hp : p ∉ S) (ha : a ∉ S) :
    Shore.d G (S ∩ Y) ≤ Shore.d G S := by
  have hf : flow G (S ∩ Y) (S ∩ Yᶜ) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    exact ite_eq_right fun he => mem_compl.mp hj'
      (h.closed _ (mem_inter.mp hi).2 _ ⟨ne_of_mem_of_not_mem hj hp,ne_of_mem_of_not_mem hj ha⟩ he)
  have := Shore.split G S Y
  omega

theorem Slice.join_safe (h : Slice G p a Y) (hu : Slice G p a U) (hd : Disjoint Y U)
    (hb : ConnectedOn G univ 2) (hc : Subcubic G) (hne : p ≠ a)
    (hn : U.Nonempty) (hx : u ∈ Y) (he : G.Adj p u)
    (ha : 2 ≤ (neigh G p ∩ Y).card)
    (haway : ∀ T ⊆ Y, u ∈ T → Shore.d G T ≠ 2) : Shore.Safe G p u := by
  let H := breakAt G p u
  have ht := nonseparable hb hc
  have hY : Slice H p a Y := h.keep (break_le _ _ _) (fun i hi j hj hij =>
    ⟨hij,fun eq => (h.inside _ hi).1 eq.1,fun eq => (h.inside _ hj).1 eq.2⟩)
  have hU : Slice H p a U := hu.keep (break_le _ _ _) (fun i hi j hj hij =>
    ⟨hij,fun eq => (hu.inside _ hi).1 eq.1,fun eq => (hu.inside _ hj).1 eq.2⟩)

  have hpa : (neigh H p ∩ Y).Nonempty := by
    obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < ((neigh G p ∩ Y).erase u).card by
      rw [card_erase_of_mem (mem_inter.mpr ⟨mem_neigh.mpr he,hx⟩)]
      omega)
    obtain ⟨hxu,hx'⟩ := mem_erase.mp hx'
    obtain ⟨hxp,hx'⟩ := mem_inter.mp hx'
    exact ⟨x,mem_inter.mpr ⟨mem_neigh.mpr ⟨mem_neigh.mp hxp,fun h => hxu h.2,
       fun h => he.ne h.1⟩,hx'⟩⟩
  have hpb : (neigh H p ∩ U).Nonempty := by
    obtain ⟨x,hx'⟩ := hu.attached ht hne hn
    obtain ⟨hxp,hx'⟩ := mem_inter.mp hx'
    exact ⟨x,mem_inter.mpr ⟨mem_neigh.mpr ⟨mem_neigh.mp hxp,
      fun h => disjoint_left.mp hd hx (h.2 ▸ hx'),fun h => he.ne h.1⟩,hx'⟩⟩
  have heq : neigh H a = neigh G a := by
    ext i
    rw [mem_neigh,mem_neigh]
    exact ⟨fun h => h.1,fun h => ⟨h,fun h => hne h.1.symm,fun h => (hY.inside _ hx).2 h.1.symm⟩⟩
  have hbase : ConnectedOn H univ 2 := by
    apply hY.restore hU hd hpa (by rw [heq];exact h.rev.attached ht hne.symm ⟨u,hx⟩)
      hpb (by rw [heq];exact hu.rev.attached ht hne.symm hn)
    intro T hT hp hnot
    unfold H
    obtain ⟨i,hi⟩ := hT
    have := hb T i (mem_univ _) hi p (mem_univ _) hp
    by_cases hu' : u ∈ T
    · have hs := h.mono_cut hp hnot
      have ht := hb (T ∩ Y) u (mem_univ _) (by simp [hu',hx]) p (mem_univ _) (by simp [hp])
      have hn' := haway (T ∩ Y) inter_subset_right (by simp [hu',hx])
      have he' := break_eq he T
      rw [ite_eq_right (by simp [hp,hu'])] at he'
      omega
    have he' := break_eq he T
    rw [ite_eq_left (by simp [hp,hu'])] at he'
    omega
  intro S hps hus
  have := hbase S p (mem_univ _) hps u (mem_univ _) hus
  unfold H at this
  rw [break_eq he S,ite_eq_right (by simp [hps,hus])]
  omega

end Gap.Source

