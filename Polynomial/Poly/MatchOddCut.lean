import Poly.MatchPairCut

/-! # Minimum odd-cut separation via a quadratic number of flow calls -/
namespace Poly.Matching.Cuts
open Finset
variable {V : Type} [DecidableEq V] {r : V} {f : Finset V → ℚ}
  {A B S : Finset V} {u v x y : V}
variable {E : Type} [Fintype E] [Fintype V] (a b : E → V) (z : Point E)
variable (r : V) (m : MinCut V (E ⊕ V)) (W : List V)

def scan : List (Finset V) → Finset V
  | [] => {r}
  | A::L =>
    let B := scan L
    if A.card % 2 = 1 ∧ weight a b z A ≤ weight a b z B then A else B

omit [Fintype V] in
theorem scan_ok (L : List (Finset V)) :
    Odd (scan a b z r L).card ∧ ∀ A ∈ L, Odd A.card →
      weight a b z (scan a b z r L) ≤ weight a b z A := by
  induction L with
  | nil => simp [scan]
  | cons A L ih =>
    rw [scan]
    dsimp only
    split
    next h =>
      refine ⟨Nat.odd_iff.mpr h.1,?_⟩
      intro S hs ho
      rcases List.mem_cons.mp hs with rfl|hs
      · exact le_rfl
      exact h.2.trans (ih.2 _ hs ho)
    next h =>
      refine ⟨ih.1,?_⟩
      intro S hs ho
      rcases List.mem_cons.mp hs with rfl|hs
      · exact le_of_not_ge (fun he => h ⟨Nat.odd_iff.mp ho,he⟩)
      exact ih.2 _ hs ho

def minimumOdd := scan a b z r (pool a b z r m W)

theorem odd_compl (he : Even (Fintype.card V)) (ho : Odd S.card) : Odd Sᶜ.card := by
  have h := Nat.even_iff.mp he
  have h' := Nat.odd_iff.mp ho
  have := card_le_univ S
  rw [Nat.odd_iff,card_compl]
  omega

theorem minimumOdd_ok (hm : MinCutOK m) (hw : ∀ i, i ∈ W) (he : Even (Fintype.card V))
    (hp : ∀ e, 0 ≤ z.r e) :
    Odd (minimumOdd a b z r m W).card ∧ ∀ S, Odd S.card →
      weight a b z (minimumOdd a b z r m W) ≤ weight a b z S := by
  obtain ⟨ho,hmin⟩ := scan_ok a b z r (pool a b z r m W)
  refine ⟨ho,fun S hs => ?_⟩
  have hor : Odd (orient r S).card := by
    unfold orient
    split
    · exact odd_compl he hs
    exact hs
  obtain ⟨A,ha,ha',hle⟩ := odd_min he (aug_good a b z hp) (pool_ok a b z r m hm hp hw)
    (orient_out _ _) hor
  exact (hmin A ha ha').trans ((aug_order a b z hle).trans_eq (orient_eq a b z r S))

def system : System E where
  star := fun C => ∃ v, C = univ.filter fun e => a e = v ∨ b e = v
  odd := fun C => ∃ S, Odd S.card ∧ C = edges a b S
  cover := fun e => ⟨_,⟨a e,rfl⟩,mem_filter.mpr ⟨mem_univ _,.inl rfl⟩⟩

def separate (z : Point E) : Option (Finset E) :=
  let C := edges a b (minimumOdd a b z r m W)
  if slack z C < 0 then some C else none

theorem separate_ok (hm : MinCutOK m) (hw : ∀ i, i ∈ W) (he : Even (Fintype.card V))
    (hp : ∀ e, 0 ≤ z.r e) :
    SepSpec (system a b) z (separate a b r m W z) := by
  obtain ⟨ho,hmin⟩ := minimumOdd_ok a b z r m W hm hw he hp
  have hle (S : Finset V) (hs : Odd S.card) :
      slack z (edges a b (minimumOdd a b z r m W)) ≤ slack z (edges a b S) :=
    sub_le_sub (hmin S hs) le_rfl
  unfold separate
  dsimp only
  split
  next h =>
    refine ⟨⟨_,ho,rfl⟩,h,?_⟩
    rintro _ ⟨S,hs,rfl⟩
    exact hle S hs
  next h =>
    change Pass (system a b) z
    rintro _ ⟨S,hs,rfl⟩
    exact (not_lt.mp h).trans (hle S hs)

end Poly.Matching.Cuts
