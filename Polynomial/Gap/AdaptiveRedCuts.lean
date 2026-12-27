import Gap.AdaptiveMarkedMember

/-! # Two distinct red orbits and small cuts -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j b c : V} {S T C : Finset V}

structure TwoRings (G : SimpleGraph V) (p a : V) (C : Finset V) (F : SimpleGraph V) : Prop
    extends Marked G p a C F where
  hp : (neigh G p).card = 3
  ha : (neigh G a).card = 3
  apart : ¬ F.Reachable p a
  cover : ∀ i ∈ C, F.Reachable p i ∨ F.Reachable a i

namespace TwoRings

lemma degree_sum (G : SimpleGraph V) (S : Finset V) :
    (∑ i ∈ S, (neigh G i).card) = (∑ i ∈ S, (neigh G i ∩ S).card) + d G S := by
  unfold d cut
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ht : neigh G i ∩ Sᶜ = Sᶜ.filter (G.Adj i) := by ext; simp [and_comm]
  have h := card_inter_add_card_sdiff (neigh G i) S
  rw [sdiff_eq_inter_compl] at h
  rw [ht,card_filter] at h
  exact h.symm

lemma monotone (hh : F ≤ G) (S : Finset V) : d F S ≤ d G S := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases he : F.Adj i j
  · simp [m,he,hh he]
  simp [m,he]

lemma crossing (hi : i ∈ S) (hj : j ∉ S) (he : F.Adj i j) : 0 < d F S := by
  have hh := break_eq he S
  rw [ite_eq_right (show ¬ (i ∈ S ↔ j ∈ S) by tauto)] at hh
  omega

lemma stays (hz : d F S = 0) (hi : i ∈ S) (hr : F.Reachable i j) : j ∈ S := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hi
  | tail _ he ih =>
    by_contra hn
    have := crossing ih hn he
    omega

variable (h : TwoRings G p a C F)
include h

lemma rev : TwoRings G a p C F :=
  ⟨h.toMarked.rev,h.ha,h.hp,fun hh => h.apart hh.symm,fun _ hi => (h.cover _ hi).symm⟩

lemma all (i) (hi : i ∈ C) : (neigh G i).card = 3 :=
  h.toMarked.all_cubic h.hp (fun _ => h.ha) _ hi

lemma pc : p ∈ C := h.cubic _ h.hp

lemma ac : a ∈ C := h.cubic _ h.ha

lemma even (S : Finset V) : Even (d F S) := by
  have he (i) : (neigh F i).card = if i ∈ C then 2 else 0 := by
    split
    · exact h.two _ (by assumption)
    next hn =>
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun j he => hn (h.red _ _ (mem_neigh.mp he))
  have hs := degree_sum F S
  simp_rw [he] at hs
  rw [← sum_filter,sum_const,smul_eq_mul] at hs
  obtain ⟨n,hn⟩ := Lines.internal_even F S
  exact ⟨(S.filter (· ∈ C)).card - n,by omega⟩

lemma red_split (hi : i ∈ S) (hj : j ∉ S) (hr : F.Reachable i j) : 2 ≤ d F S := by
  have hn : d F S ≠ 0 := fun he => hj (stays he hi hr)
  obtain ⟨n,hn'⟩ := h.even S
  omega

lemma red_four (hp : p ∈ S) (hx : x ∉ S) (he : F.Adj p x)
    (ha : ¬ (a ∈ S ↔ y ∈ S)) (hf : F.Adj a y) : 4 ≤ d F S := by
  let P := orbit F p
  let A := S ∩ P
  let B := S \ P
  have hA : 2 ≤ d F A := h.red_split (mem_inter.mpr ⟨hp,orbit_mem.mpr .rfl⟩)
    (fun h => hx (mem_inter.mp h).1) he.reachable
  have hay : ¬ F.Reachable p y := fun he => h.apart (he.trans hf.symm.reachable)
  have hab : a ∈ B ↔ a ∈ S := by simp [B,P,h.apart]
  have hyb : y ∈ B ↔ y ∈ S := by simp [B,P,hay]
  have hB : 2 ≤ d F B := by
    by_cases hm : a ∈ S
    · exact h.red_split (hab.mpr hm) (by tauto : y ∉ B) hf.reachable
    exact h.red_split (hyb.mpr (by tauto)) (by tauto : a ∉ B) hf.symm.reachable
  have hz : flow F A B = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right fun e => (mem_sdiff.mp hj).2
      (orbit_mem.mpr ((orbit_mem.mp (mem_inter.mp hi).2).trans e.reachable))
  have hd := Shore.partition F (show Disjoint A B from
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2)
  have hu : A ∪ B = S := by ext; simp [A,B]
  rw [hu,hz] at hd
  omega

lemma together (hp : p ∈ S) (ha : a ∉ S) (hs : d G S = 2) : d F S = 2 := by
  have hi : d F S ≤ 2 := hs ▸ monotone h.host S
  by_contra hn
  have hz : d F S = 0 := by obtain ⟨k,hk⟩ := h.even S;omega
  have he : S.filter (· ∈ C) = orbit F p := by
    ext i
    rw [mem_filter,orbit_mem]
    refine ⟨fun hi => (h.cover _ hi.2).resolve_right (fun hr =>
      ha (stays hz hi.1 hr.symm)),fun hr => ⟨stays hz hp hr,h.part h.pc (orbit_mem.mpr hr)⟩⟩
  have deg (i) : (neigh G i).card = 2 + (if i ∈ C then 1 else 0) := by
    split
    · exact h.all _ (by assumption)
    next hn => exact (h.alternatives i).resolve_right (fun hh => hn (h.cubic _ hh))
  have hh := degree_sum G S
  simp_rw [deg] at hh
  rw [sum_add_distrib,← card_filter,he,sum_const,smul_eq_mul,hs] at hh
  obtain ⟨n,hn⟩ := Lines.internal_even G S
  obtain ⟨k,hk⟩ := h.odd _ h.pc
  omega

lemma nonred (hp : p ∈ S) (ha : a ∉ S) (hs : d G S = 2) (hi : i ∈ S) (hj : j ∉ S)
    (he : G.Adj i j) : F.Adj i j := by
  by_contra hn
  have sub : F ≤ breakAt G i j := fun u v hf => ⟨h.host hf,
    fun he => hn (he.1 ▸ he.2 ▸ hf),fun he => hn (he.1 ▸ he.2 ▸ hf.symm)⟩
  have hh := monotone sub S
  have h' := break_eq he S
  rw [ite_eq_right (show ¬(i ∈ S ↔ j ∈ S) by tauto)] at h'
  have := h.together hp ha hs
  omega

end TwoRings
end Gap.Adaptive
