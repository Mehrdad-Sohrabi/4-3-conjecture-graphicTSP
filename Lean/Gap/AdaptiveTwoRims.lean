import Gap.AdaptiveArms

/-! # A perfect matching using the common edge and omitting both second spares

This is the final matching case of the adaptive construction. Its proof
uses Tutte's theorem only on the graph with the two ends of the common
edge removed. The degree-two cycles need only be edge-disjoint.
-/
noncomputable section
namespace Gap.Adaptive.Obstruction
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
variable {J : MGraph} {b d e : J.Edge} {z c : ℕ}
    {I : Type} [Fintype I] {B : Finset ℕ} {O : I → Finset ℕ}

lemma one_le_sum (F : I → ℕ) (i : I) : F i ≤ ∑ j, F j :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma two_le_sum (F : I → ℕ) {i j : I} (h : i ≠ j) : F i + F j ≤ ∑ k, F k := by
  rw [← sum_pair h]
  exact sum_le_sum_of_subset (subset_univ _)

lemma rim_cross (h : Primitive J) (P : Arm b d e z) {S : Finset ℕ}
    (hz : z ∉ S) (hx : P.x ∈ S) : 2 ≤ (P.rim.filter (Crosses J S.toList)).card := by
  let R (f : J.Edge) := f ∈ P.rim
  let decR : DecidablePred R := fun _ => Classical.propDecidable _
  have two := sum_degIn h.wf.fst_ne_snd R S
  have even := even_sum (s := S) (degIn J R) (fun v _ => P.even v)
  have eq : (univ.filter fun f => R f ∧ ((J.ends f).1 ∈ S ↔ (J.ends f).2 ∉ S)) =
      P.rim.filter (Crosses J S.toList) := by
    ext f; simp [Crosses,R]
  rw [eq] at two
  have hp : 0 < (P.rim.filter (Crosses J S.toList)).card :=
    card_pos.mpr ⟨P.a,mem_filter.mpr ⟨P.mem₁,(cross_ends P.start).mpr (by tauto)⟩⟩
  rw [two,Nat.even_iff] at even
  omega

lemma six_cross (h : Primitive J) (P : Arm b d e z) (Q : Arm b e d c)
    (hd : Disjoint P.rim Q.rim) (hne : d ≠ e)
    {S : Finset ℕ} (hz : z ∉ S) (hc : c ∉ S) (hx : P.x ∈ S) (hy : Q.x ∈ S)
    (h₁ : Crosses J S.toList d) (h₂ : Crosses J S.toList e) :
    6 ≤ (boundary J S).card := by
  let X := P.rim.filter (Crosses J S.toList)
  let Y := Q.rim.filter (Crosses J S.toList)
  have eq : Disjoint X Y := disjoint_filter_filter hd
  have sep : Disjoint (X ∪ Y) ({d,e} : Finset J.Edge) := by
    have hpd := P.out₂
    have hpe := P.out₃
    have hqd := Q.out₃
    have hqe := Q.out₂
    simp only [disjoint_left,X,Y,mem_union,mem_filter,mem_insert,mem_singleton]
    grind
  have sub : (X ∪ Y) ∪ {d,e} ⊆ boundary J S := by
    intro f hf
    simp only [boundary,X,Y,mem_union,mem_filter,mem_univ,true_and,mem_insert,mem_singleton] at hf ⊢
    grind
  have hh := card_le_card sub
  rw [card_union_of_disjoint sep,card_union_of_disjoint eq,card_pair hne] at hh
  have hx' : 2 ≤ X.card := rim_cross h P hz hx
  have hy' : 2 ≤ Y.card := rim_cross h Q hc hy
  omega

lemma no_barrier (h : Primitive J) (hb : Joins b z c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hne : d ≠ e) (P : Arm b d e z) (Q : Arm b e d c) (hd : Disjoint P.rim Q.rim)
    (A : Barrier J z c d e B O) : False := by
  have hrev : Joins b c z := Or.symm hb
  let F := slack B O b d e
  let H := extra J O
  have bound : (∑ i, H i) + ∑ f, F f ≤ 2 := A.budget h hb
  have hp : P.a ≠ d := ne_of_mem_of_not_mem P.mem₁ P.out₂
  have hq : Q.a ≠ e := ne_of_mem_of_not_mem Q.mem₁ Q.out₂
  have left := A.fork P hbd
  have right := A.swap.fork Q hbe
  rw [slack_swap B O b e d Q.a,slack_swap B O b e d e] at right
  change _ ∨ 2 ≤ F P.a + F d at left
  change _ ∨ 2 ≤ F Q.a + F e at right
  rcases left with ⟨i,hx,hy⟩|hw
  · have hi : 2 ≤ H i := A.extra_two h hb P i hx hy
    have hi' := one_le_sum H i
    rcases right with ⟨j,hu,hv⟩|hw'
    · have hj : 2 ≤ H j := A.swap.extra_two h hrev Q j hu hv
      have same : i = j := by
        by_contra hn
        have := two_le_sum H hn
        omega
      subst j
      have hd₁ : F d = 0 := by have := one_le_sum F d; omega
      have he₁ : slack B O b e d e = 0 := by
        rw [slack_swap]
        change F e = 0
        have := one_le_sum F e
        omega
      have six := six_cross h P Q hd hne (fun hh => A.outside i _ hh A.left)
        (fun hh => A.outside i _ hh A.right) hx hu
        (A.forced_cross hbd i _ hy P.spare hd₁) (A.swap.forced_cross hbe i _ hv Q.spare he₁)
      change (boundary J (O i)).card - 3 ≤ _ at hi'
      omega
    · have := two_le_sum F hq
      omega
  rcases right with ⟨j,hu,hv⟩|hw'
  · have hj : 2 ≤ H j := A.swap.extra_two h hrev Q j hu hv
    have := one_le_sum H j
    have := two_le_sum F hp
    omega
  have hp' : P.a ≠ e := ne_of_mem_of_not_mem P.mem₁ P.out₃
  have hq' : Q.a ≠ d := ne_of_mem_of_not_mem Q.mem₁ Q.out₃
  have hpq : P.a ≠ Q.a := fun he => disjoint_left.mp hd P.mem₁ (he.symm ▸ Q.mem₁)
  have sep : Disjoint ({P.a,d} : Finset J.Edge) {Q.a,e} := by
    simp only [disjoint_left,mem_insert,mem_singleton]
    grind
  have both := sum_le_sum_of_subset (f := F) (subset_univ ({P.a,d} ∪ {Q.a,e}))
  rw [sum_union sep,sum_pair hp,sum_pair hq] at both
  omega

theorem even_pair (h : Primitive J) (hs : SimpleStars J) (hb : Joins b z c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hne : d ≠ e)
    (P : Arm b d e z) (Q : Arm b e d c) (hd : Disjoint P.rim Q.rim) :
    ∃ M, IsPerfectMatching J M ∧ M b ∧ ¬ M d ∧ ¬ M e := by
  by_contra hn
  obtain ⟨I,inst,B,O,A⟩ := barrier_of_not_match h hs hb hbd hbe hn
  exact no_barrier h hb hbd hbe hne P Q hd A

end Gap.Adaptive.Obstruction
