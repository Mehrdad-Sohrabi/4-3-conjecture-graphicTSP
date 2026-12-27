import Gap.CircleGate

/-!
# Port geometry in Section 7

Close pairs have at least one arc satisfying the hypothesis of close_law.
If ports split into two nonempty parts without a close pair across the
split, there are just two ports, or exactly three on an odd cycle.
-/

namespace Gap.Circle
open Finset
variable {q : ℕ} {a b c d : Fin q}

def Close (a b : Fin q) : Prop :=
  2 * (arc a b).card + 2 ≤ q ∨ 2 * (arc b a).card + 2 ≤ q

private def Far (a b : Fin q) : Prop :=
  (q ≤ 2*(b:ℕ) + 1 - 2*(a:ℕ) ∧ 2*(b:ℕ) ≤ q + 1 + 2*(a:ℕ)) ∨
  (q ≤ 2*(a:ℕ) + 1 - 2*(b:ℕ) ∧ 2*(a:ℕ) ≤ q + 1 + 2*(b:ℕ))

private lemma not_close (hne : a ≠ b) (hc : ¬ Close a b) : Far a b := by
  unfold Close arc at hc
  unfold Far
  split_ifs at hc <;> simp only [card_compl,Fintype.card_fin,Fin.card_Ico] at hc <;> omega

private lemma Far.rev (h : Far a b) : Far b a := h.symm

private lemma adjacent (hab : Far a b) (hac : Far a c) (hbc : b < c) :
    Odd q ∧ ((b.val + 1 = c.val ∧
        (2*a.val = b.val + c.val + q ∨ 2*a.val + q = b.val + c.val)) ∨
      (b.val = 0 ∧ c.val + 1 = q ∧ 2*a.val + 1 = q)) := by
  rw [Nat.odd_iff]
  unfold Far at *
  omega

private lemma one_common (hq : 4 ≤ q) (hab : Far a b) (hac : Far a c)
    (hdb : Far d b) (hdc : Far d c) (hbc : b ≠ c) : a = d := by
  rcases lt_or_gt_of_ne hbc with h|h
  · have := adjacent hab hac h
    have := adjacent hdb hdc h
    omega
  · have := adjacent hac hab h
    have := adjacent hdc hdb h
    omega

private lemma two_bound (hq : 4 ≤ q) {S : Finset (Fin q)}
    (h : ∀ b ∈ S, Far a b) : S.card ≤ 2 := by
  by_contra! ht
  obtain ⟨b,c,d,hb,hc,hd,hbc,hbd,hcd⟩ := two_lt_card_iff.mp ht
  have hbb := h b hb
  have hcc := h c hc
  have hdd := h d hd
  unfold Far at hbb hcc hdd
  omega

private lemma odd_of_two {S : Finset (Fin q)} (h : ∀ b ∈ S, Far a b)
    (ht : S.card = 2) : Odd q := by
  obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp ht
  have hb := h b (by simp)
  have hc := h c (by simp)
  rcases lt_or_gt_of_ne hbc with h|h
  · exact (adjacent hb hc h).1
  · exact (adjacent hc hb h).1

theorem disconnected_ports (hq : 4 ≤ q) (A B : Finset (Fin q))
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (h : ∀ i ∈ A, ∀ j ∈ B, ¬ Close i j) :
    (A ∪ B).card = 2 ∨ ((A ∪ B).card = 3 ∧ Odd q) := by
  have hf (i : Fin q) (hi : i ∈ A) (j : Fin q) (hj : j ∈ B) : Far i j :=
    not_close (fun he => disjoint_left.mp hd hi (he.symm ▸ hj)) (h i hi j hj)
  have h₁ := card_pos.mpr ha
  have h₂ := card_pos.mpr hb
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hA := two_bound hq (S:=A) (a:=b) (fun i hi => (hf i hi b hb).rev)
  have hB := two_bound hq (hf a ha)
  have hn : ¬ (A.card = 2 ∧ B.card = 2) := by
    rintro ⟨h2,h3⟩
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
    obtain ⟨k,l,hkl,rfl⟩ := card_eq_two.mp h3
    exact hij (one_common hq (hf i (by simp) k (by simp)) (hf i (by simp) l (by simp))
      (hf j (by simp) k (by simp)) (hf j (by simp) l (by simp)) hkl)
  rw [card_union_of_disjoint hd]
  by_cases hsum : A.card + B.card = 2
  · exact Or.inl hsum
  refine Or.inr ⟨by omega,?_⟩
  rcases (show A.card = 2 ∨ B.card = 2 by omega) with h|h
  · exact odd_of_two (fun i hi => (hf i hi b hb).rev) h
  · exact odd_of_two (hf a ha) h

end Gap.Circle
