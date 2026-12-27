import Poly.PlainTurn

/-! # Recognizing a usable pair of wheel ports without choosing cycle coordinates

Delete the two contact vertices. A nonempty component can only be an open
arc or the union of the two open arcs. The only obstruction to a short arc
or a transverse chord is a nearly balanced split into two components.
-/
namespace Poly.Plain
open Gap Gap.Circle Gap.Contraction Gap.Ear Finset
open scoped Classical

variable {m : ℕ} {a b i : Fin m}

def segment (a b : Fin m) := (arc a b).erase a

theorem inside_arc : i ∈ segment a b ↔
    if a.val < b.val then a.val < i.val ∧ i.val < b.val else
      a.val < i.val ∨ i.val < b.val := by
  simp only [segment,mem_erase,arc,Fin.lt_def]
  split <;> simp only [mem_compl,mem_Ico,Fin.lt_def,Fin.le_def] <;> omega

theorem inside_ne (h : i ∈ segment a b) : i ≠ a ∧ i ≠ b := by
  rw [inside_arc] at h
  split at h <;> omega

theorem together (_hn : a ≠ b) :
    i ∈ segment a b ∨ i ∈ segment b a ↔ i ≠ a ∧ i ≠ b := by
  rw [inside_arc,inside_arc]
  split_ifs <;> omega

theorem apart (hn : a ≠ b) : Disjoint (segment a b) (segment b a) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  rw [inside_arc] at hx hy
  split_ifs at hx hy <;> omega

theorem size (a b : Fin m) : (segment a b).card + 1 = (arc a b).card := by
  exact card_erase_add_one (by unfold arc; split <;> simp_all)

theorem total (hn : a ≠ b) : (segment a b).card + (segment b a).card + 2 = m := by
  have := size a b
  have := size b a
  unfold arc at *
  split_ifs at * <;> simp only [card_compl,Fintype.card_fin,Fin.card_Ico] at * <;> omega

def offset (a i : Fin m) := if a.val < i.val then i.val - a.val else m + i.val - a.val

theorem back (_hn : a ≠ b) (hi : i ∈ segment a b)
    (hn' : i ≠ finRotate m a) :
    (finRotate m).symm i ∈ segment a b ∧ offset a ((finRotate m).symm i) < offset a i := by
  rw [inside_arc] at hi ⊢
  rw [ne_eq,← Fin.val_inj,step_val] at hn'
  unfold offset
  simp only [prev_val]
  split_ifs at * <;> omega

theorem monochrome (hn : a ≠ b) {P : Fin m → Prop}
    (h : ∀ i ∈ segment a b, finRotate m i ∈ segment a b → (P i ↔ P (finRotate m i))) :
    ∀ i ∈ segment a b, P i ↔ P (finRotate m a) := by
  suffices ∀ k, ∀ i ∈ segment a b, offset a i = k → (P i ↔ P (finRotate m a)) from
    fun i hi => this _ i hi rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi he
    by_cases ht : i = finRotate m a
    · rw [ht]
    obtain ⟨hp,hl⟩ := back hn hi ht
    have hs := h _ hp (by simpa only [Equiv.apply_symm_apply] using hi)
    rw [Equiv.apply_symm_apply] at hs
    exact hs.symm.trans (ih _ (hl.trans_eq he) _ hp rfl)

def Middle (n r : ℕ) : Prop := n < 2*r + 4 ∧ 2*r < n

theorem split_size (hn : a ≠ b) (hm : 4 ≤ m) (P : Finset (Fin m))
    (hs : P.Nonempty) (hp : ∀ i ∈ P, i ≠ a ∧ i ≠ b)
    (h : ∀ i, i ≠ a → i ≠ b → finRotate m i ≠ a → finRotate m i ≠ b →
      (i ∈ P ↔ finRotate m i ∈ P)) :
    P = segment a b ∨ P = segment b a ∨ ¬ Middle m P.card := by
  have mono {x y : Fin m} (hxy : x ≠ y) (hz : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
      ∀ i ∈ segment x y, i ∈ P ↔ finRotate m x ∈ P := by
    apply monochrome hxy
    intro i hi hj
    obtain ⟨hi₁,hi₂⟩ := inside_ne hi
    obtain ⟨hj₁,hj₂⟩ := inside_ne hj
    grind
  have h₁ := mono hn (.inl ⟨rfl,rfl⟩)
  have h₂ := mono hn.symm (.inr ⟨rfl,rfl⟩)
  have h₃ : ∀ i, i ∈ P ↔
      (i ∈ segment a b ∧ finRotate m a ∈ P) ∨ (i ∈ segment b a ∧ finRotate m b ∈ P) := by
    intro i
    constructor
    · intro hi
      exact ((together hn).mpr (hp i hi)).imp (fun ha => ⟨ha,(h₁ _ ha).mp hi⟩)
        (fun hb => ⟨hb,(h₂ _ hb).mp hi⟩)
    exact fun hh => hh.elim (fun h => (h₁ _ h.1).mpr h.2) (fun h => (h₂ _ h.1).mpr h.2)
  by_cases ha : finRotate m a ∈ P
  · by_cases hb : finRotate m b ∈ P
    · have he : P = segment a b ∪ segment b a := by ext; rw [h₃]; simp only [ha,hb,and_true,and_false,false_or,or_false,mem_union,not_true_eq_false]
      right;right
      rw [he,card_union_of_disjoint (apart hn)]
      unfold Middle
      have := total hn
      omega
    left; ext; rw [h₃]; simp only [ha,hb,and_true,and_false,false_or,or_false,mem_union,not_true_eq_false]
  by_cases hb : finRotate m b ∈ P
  · right;left;ext;rw [h₃]; simp only [ha,hb,and_true,and_false,false_or,or_false,mem_union,not_true_eq_false]
  obtain ⟨i,hi⟩ := hs
  rw [h₃] at hi; simp only [ha,hb,and_true,and_false,false_or,or_false,mem_union,not_true_eq_false] at hi

end Poly.Plain
