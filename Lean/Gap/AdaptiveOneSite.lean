import Gap.AdaptiveSmallArm

/-! # Deleting at just one cubic site -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {p a x y q w u v : V} {S T C : Finset V}

structure SingleSite (G : SimpleGraph V) (p a : V) (C : Finset V) : Prop where
  base : Conditions G C p a
  sub : Subcubic G
  cubic : (neigh G p).card = 3
  terminal : (neigh G a).card = 2
  marked : ∀ i, (neigh G i).card = 3 → i ∈ C
  ordinary : ∀ i ∈ C, i ≠ a → (neigh G i).card = 3

namespace SingleSite
variable (h : SingleSite G p a C)
include h

lemma ne : p ≠ a := by
  have := h.cubic
  have := h.terminal
  grind

lemma choose (f : Shore.Fork G C p u v) :
    ∃ x y, x ≠ a ∧ x ≠ y ∧ G.Adj p x ∧ G.Adj p y ∧ x ∈ C ∧ y ∈ C ∧ Safe G p x := by
  have other (i : V) (hi : i ∈ C) (he : G.Adj p i) (ha : G.Adj p a) (hne : i ≠ a) :
      Safe G p i := by
    intro S hp hiS
    by_contra! hh
    obtain ⟨haS,h2⟩ := h.base.separates hi hp hiS hh
    have hlt := Shore.transfer G hp hiS haS hne he ha f.deg
    by_cases hne : (S.erase p).Nonempty
    · obtain ⟨w,hw⟩ := hne
      have := h.base.base _ w (mem_univ _) hw p (mem_univ _) (notMem_erase _ _)
      omega
    rw [← insert_erase hp,not_nonempty_iff_eq_empty.mp hne,insert_empty_eq,f.deg] at h2
    omega
  by_cases hu : u = a
  · subst u
    exact ⟨v,a,f.diff.symm,f.diff.symm,f.right,f.left,f.vc,f.uc,
      other _ f.vc f.right f.left f.diff.symm⟩
  by_cases hv : v = a
  · subst v
    exact ⟨u,a,f.diff,f.diff,f.left,f.right,f.uc,f.vc,other _ f.uc f.left f.right f.diff⟩
  rcases Shore.one h.base f with hh|hh
  · exact ⟨u,v,hu,f.diff,f.left,f.right,f.uc,f.vc,hh⟩
  exact ⟨v,u,hv,f.diff.symm,f.right,f.left,f.vc,f.uc,hh⟩

lemma reduced (hxa : x ≠ a) (he : G.Adj p x) (hs : Safe G p x) :
    Reduced G (breakAt G p x) p a := by
  refine ⟨break_le _ _ _,hs.delete h.base.base he,?_,?_⟩
  · rw [← Shore.singleton,Shore.ends he (by rw [Shore.singleton,h.cubic])]
  rw [← Shore.singleton,Shore.away he h.ne.symm hxa,Shore.singleton,h.terminal]

lemma meets (he : G.Adj p x)
    (hs : Small (breakAt G p x) p q S) (hp : p ∉ S) : a ∈ S ∨ x ∈ S := by
  by_contra! hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S.filter (Core (breakAt G p x) p q)).card by
    rw [hs.2.2];decide)
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  have hq : q ∉ S := mt hs.2.1.mpr hp
  have hd := (hc.resolve_left (ne_of_mem_of_not_mem hi hp)).resolve_left
    (ne_of_mem_of_not_mem hi hq)
  have hg : (neigh G i).card = 3 := by
    rw [← Shore.singleton,break_eq he,Shore.singleton,hd,
      ite_eq_left (show p ∈ ({i} : Finset V) ↔ x ∈ ({i} : Finset V) by
        simp [ne_of_mem_of_not_mem hi hp |>.symm,ne_of_mem_of_not_mem hi hn.2 |>.symm])]
  have hl := h.base.away S hp hn.1 i (h.marked i hg) hi
  rw [break_eq he,hs.1,ite_eq_left (iff_of_false hp hn.2)] at hl
  contradiction

lemma locate (he : G.Adj p x) (ht : Twin (breakAt G p x) p q)
    (hor : (q = a ∧ w = x) ∨ (q = x ∧ w = a)) :
    ∃ T, Small (breakAt G p x) p q T ∧ p ∈ T ∧ w ∉ T := by
  obtain ⟨S,T,hS,hT,hd⟩ := ht
  have key (A) (hA : Small (breakAt G p x) p q A) (hp : p ∉ A) : w ∈ A := by
    have hq := mt hA.2.1.mpr hp
    have := h.meets he hA hp
    grind
  by_cases hs : p ∈ S
  · have hw := key _ hT (disjoint_left.mp hd hs)
    exact ⟨S,hS,hs,disjoint_left.mp hd.symm hw⟩
  have hw := key _ hS hs
  have hw' := disjoint_left.mp hd hw
  exact ⟨T,hT,by_contra fun h' => hw' (key _ hT h'),hw'⟩

lemma cycle (hc : Reduced G H p a)
    (hpa : H.Adj p a) (hn : ¬ ∃ i, (neigh H i).card = 3) : Strict G p a := by
  have hu (i) : (neigh H i).card = 2 := by
    have hs : (neigh H i).card ≤ 3 := Shore.down h.sub hc.1 _
    obtain ⟨j,hj⟩ : ∃ j, j ≠ i := by by_cases hi : p = i; exact ⟨a,hi ▸ h.ne.symm⟩;exact ⟨p,hi⟩
    have hd := hc.2.1 {i} _ (mem_univ _) (mem_singleton_self _) j (mem_univ _)
      (mt mem_singleton.mp hj)
    rw [Shore.singleton] at hd
    have := not_exists.mp hn i
    omega
  have piece : Piece H p a := ⟨h.ne,hc.2.1,Shore.down h.sub hc.1,hc.2.2.1,hc.2.2.2,
    fun _ _ _ i _ hi => (hn ⟨i,hi⟩).elim⟩
  have hs : 4 ≤ Fintype.card V := by
    have := card_lt_univ_of_notMem (s:=neigh G p) (x:=p) (by simp)
    have := h.cubic
    omega
  obtain ⟨a,o,ha,ho,hl⟩ := piece.cycle hu hpa hs
  obtain ⟨ha',ho'⟩ := lift_states hc.1 ha ho
  exact ⟨a,o,ha',ho',hl⟩

end SingleSite
end Gap.Adaptive
