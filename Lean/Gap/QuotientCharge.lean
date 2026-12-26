import Gap.QuotientTypes

/-!
# Defect accounting by member

Each piece can spend the sum of its physical slot deficits and the
payments assigned to it. In particular this covers a paid cycle, a
vacant leaf slot at a plain vertex, and all designated corners in a
ring member that is not an exceptional component.
-/
noncomputable section
namespace Gap.Cover
open Finset Slots Contraction RingLines
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G) {v w : V} {A : C.Piece}

def coin (i : V) : ℕ :=
  (if i ∈ C.P then 1 else 0) + ((if i ∈ centers C.U C.F then 1 else 0) +
  (if i ∈ (removed C.U C.F)ᶜ then vacancy C i else 0))

def allowance (A : C.Piece) := ∑ i ∈ fiber A, C.coin i

def designatedCorners (A : C.Piece) :=
  (fiber A).filter fun i => C.Corner i ∧ kept C.m i = ∅

lemma total_allowance : ∑ A : C.Piece, C.allowance A = C.defect := by
  have he : ∑ A : C.Piece, C.allowance A = ∑ i, C.coin i := by
    simp only [allowance,fiber,sum_filter]
    rw [sum_comm]
    simp
  rw [he]
  simp [coin,Cover.defect,vacancy,sum_add_distrib]
  conv => rhs; rw [← univ_inter ((removed C.U C.F)ᶜ),← filter_mem_eq_inter, sum_filter]
  simp

lemma paid_allowance (h : ¬Disjoint (fiber A) C.P) : 1 ≤ C.allowance A := by
  obtain ⟨v,hv,hp⟩ := not_disjoint_iff.mp h
  exact le_trans (by simp [coin,hp] : 1 ≤ C.coin v)
    (single_le_sum (f:=C.coin) (fun _ _ => Nat.zero_le _) hv)

lemma exceptional_allowance (h : C.Exceptional A) : 1 ≤ C.allowance A := by
  obtain ⟨v,hv,he⟩ := h
  have hc : v ∈ centers C.U C.F := mem_filter.mpr ⟨mem_univ _,he⟩
  apply le_trans _ (single_le_sum (f:=C.coin) (fun _ _ => Nat.zero_le _) (mem_fiber.mpr hv))
  simp only [coin,ite_eq_left hc]
  omega

lemma vacancy_allowance (h : ¬C.Exceptional A) (hi : v ∈ fiber A) :
    vacancy C v ≤ C.allowance A := by
  have hs := mem_compl.mpr (C.unaffected h hi)
  apply le_trans _ (single_le_sum (f:=C.coin) (fun _ _ => Nat.zero_le _) hi)
  simp only [coin,ite_eq_left hs]
  omega

lemma designated_allowance (h : ¬C.Exceptional A) :
    (C.designatedCorners A).card ≤ C.allowance A := by
  unfold designatedCorners
  rw [card_filter]
  refine sum_le_sum fun i hi => ?_
  split
  · rename_i hr
    have hm := mem_compl.mpr (C.unaffected h hi)
    simp only [coin,ite_eq_left hm,vacancy,C.cap_corner hr.1,hr.2,card_empty]
    omega
  · exact Nat.zero_le _

lemma plain_is_regular (hp : Contraction.Plain A) : ¬ C.Exceptional A := by
  intro he
  obtain ⟨⟨v,a,b,c,eq,hva,_⟩,_⟩ := C.exceptional_cycle he
  exact hva (hp v a (mem_fiber.mp (by rw [eq]; simp)) (mem_fiber.mp (by rw [eq]; simp)))

lemma plain_allowance (hp : Contraction.Plain A) :
    2 - (neigh (prescribed C.packing) A).card ≤ C.allowance A := by
  obtain ⟨v,rfl⟩ := onto C.packing A
  obtain ⟨he,hv⟩ := C.plain_slots hp
  have h := C.vacancy_allowance (C.plain_is_regular hp) ((mem_fiber (i:=v)).mpr rfl)
  unfold vacancy at h
  rw [hv] at h
  exact (congrArg (fun n => 2 - n) he).trans_le h

lemma leaf_allowance (P : Plan C.packing G) (hp : Contraction.Plain A)
    (hn : ¬ P.tree.hasChild A) : 1 ≤ C.allowance A := by
  have := C.plain_allowance hp
  have := P.small_leaf hn
  omega

/-- The number of plain leaves of a spanning tree containing the
prescribed forest is covered even before spending the allowances at
other types of members. -/
lemma plain_leaves (P : Plan C.packing G) :
    (univ.filter (fun A => Contraction.Plain A ∧ ¬ P.tree.hasChild A)).card ≤ C.defect := by
  rw [← C.total_allowance,card_filter]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    exact C.leaf_allowance P hi.1 hi.2
  · exact Nat.zero_le _

end Gap.Cover
