import Gap.AdaptiveArmSaving

/-! # A two-edge shore that exposes a doubled arm -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {p a x : V} {S T C : Finset V}

namespace Small

lemma path (h : ConnectedOn H univ 2) (hs : d H S = 2) (hp : p ∈ S) (hx : x ∈ S) :
    (H.induce (↑S : Set V)).Reachable ⟨p,hp⟩ ⟨x,hx⟩ := by
  let K := H.induce (↑S : Set V)
  let A := S.filter fun i => ∃ hi : i ∈ S, K.Reachable ⟨p,hp⟩ ⟨i,hi⟩
  let B := S \ A
  have sub : A ⊆ S := filter_subset _ _
  have hp' : p ∈ A := mem_filter.mpr ⟨hp,hp,SimpleGraph.Reachable.refl _⟩
  by_contra hn
  have hx' : x ∉ A := by
    intro he
    obtain ⟨_,hh⟩ := (mem_filter.mp he).2
    exact hn hh
  have hxB : x ∈ B := mem_sdiff.mpr ⟨hx,hx'⟩
  have hpB : p ∉ B := fun he => (mem_sdiff.mp he).2 hp'
  have h₁ := h A _ (mem_univ _) hp' _ (mem_univ _) hx'
  have h₂ := h B _ (mem_univ _) hxB _ (mem_univ _) hpB
  have h₃ : flow H A B = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi',hr⟩ := (mem_filter.mp hi).2
    apply sum_eq_zero
    intro j hj
    obtain ⟨hj',hn⟩ := mem_sdiff.mp hj
    apply ite_eq_right
    intro he
    have he' : K.Adj ⟨i,hi'⟩ ⟨j,hj'⟩ := he
    exact hn (mem_filter.mpr ⟨hj',hj',hr.trans he'.reachable⟩)
  have eq := Shore.partition H (show Disjoint A B from disjoint_left.mpr
    fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  have hu : A ∪ B = S := union_sdiff_of_subset sub
  rw [hu,h₃,hs] at eq
  omega

lemma terminal_set (h : Small H p x S) (hp : p ∈ S) (hne : p ≠ x) :
    S.filter (Core H p x) = {p,x} :=
  (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hp,Or.inl rfl⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨h.2.1.mp hp,Or.inr (Or.inl rfl)⟩)))
    (by rw [card_pair hne,h.2.2])).symm

lemma arm (h : Small (breakAt G p x) p x S)
    (hc : ConnectedOn (breakAt G p x) univ 2)
    (hd : Subcubic G) (hadj : G.Adj p x) (hp : p ∈ S) (ha : a ∉ S)
    (ht : ∀ i, G.Adj p i → G.Adj i x → i ≠ a → (neigh G i).card = 3)
    (hx : (neigh (breakAt G p x) x).card = 2) :
    ∃ r k, ArmPath (breakAt G p x) p a r k ∧ r k = x := by
  let H := breakAt G p x
  have hx' := h.2.1.mp hp
  obtain ⟨P,hP⟩ := (path hc h.1 hp hx').exists_isPath
  let r := fun i => (P.getVert i).val
  have hr (i) : r i ∈ S := (P.getVert i).property
  have h0 : r 0 = p := by simp [r]
  have hlast : r P.length = x := by simp [r]
  have edge (i) (hi : i < P.length) : H.Adj (r i) (r (i+1)) := P.adj_getVert_succ hi
  have hsimple : Arm.Simple r P.length := fun i j hi hj hlt he =>
    hlt.ne (hP.getVert_injOn (show i ≤ P.length from hi) (show j ≤ P.length from hj)
      (Subtype.ext he))
  have inner (i) (hi : i < P.length) : r (i+1) ≠ a ∧ (neigh H (r (i+1))).card = 2 := by
    refine ⟨ne_of_mem_of_not_mem (hr _) ha,?_⟩
    have hn : r (i+1) ≠ p := by rw [← h0]; exact (hsimple _ _ (by omega) hi (by omega)).symm
    by_cases he : r (i+1) = x
    · rw [he];exact hx
    have lower := hc {r (i+1)} _ (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (mt mem_singleton.mp hn.symm)
    rw [Shore.singleton] at lower
    have higher : (neigh H (r (i+1))).card ≤ 3 := Shore.down hd (break_le _ _ _) _
    change 2 ≤ (neigh H (r (i+1))).card at lower
    by_contra h'
    have hm : r (i+1) ∈ S.filter (Core H p x) :=
      mem_filter.mpr ⟨hr _,Or.inr (Or.inr (by omega))⟩
    change r (i+1) ∈ S.filter (Core (breakAt G p x) p x) at hm
    rw [terminal_set h hp hadj.ne,mem_insert,mem_singleton] at hm
    exact hm.elim hn he
  refine ⟨r,P.length,⟨?_,hsimple,h0,edge,inner⟩,hlast⟩
  by_contra! hn
  interval_cases hk : P.length
  · rw [h0] at hlast;exact hadj.ne hlast
  · have he := edge 0 (by omega)
    exact he.2.1 ⟨h0,hlast⟩
  have he := edge 0 (by omega)
  have he' := edge 1 (by omega)
  have ha' := (inner 0 (by omega)).1
  have hdegree := ht (r 1) (h0 ▸ he.1) (hlast ▸ he'.1) ha'
  have hh := (inner 0 (by omega)).2
  have hne : p ≠ r 1 := h0 ▸ he.1.ne
  have hne' : x ≠ r 1 := hlast ▸ he'.1.ne.symm
  have hd' := Shore.away hadj hne.symm hne'
  rw [Shore.singleton,Shore.singleton] at hd'
  change (neigh (breakAt G p x) (r 1)).card = 2 at hh
  omega

end Small
end Gap.Adaptive
