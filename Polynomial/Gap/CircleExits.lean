import Gap.Circle

/-!
# Two outgoing edges with a third effective site (Section 6)

Put the two sites at 0 and k. The local hypotheses below are precisely
the implications needed from saturation at the two split vertices.
The proof is pointwise and hence also applies to dependent bits.
-/

noncomputable section
namespace Gap.Circle
open Finset Labelled
variable {q : ℕ} {k : Fin q}

def leftZeros (k : Fin q) (U : Finset (Fin q)) := U.filter (· < k)
def rightZeros (k : Fin q) (U : Finset (Fin q)) := U.filter (k ≤ ·)

def Both (k : Fin q) (U : Finset (Fin q)) (h r : Bool) : Prop :=
  h = true ∧ r = true ∧ (leftZeros k U).Nonempty ∧ (rightZeros k U).Nonempty

instance (k : Fin q) (U : Finset (Fin q)) (h r : Bool) :
    Decidable (Both k U h r) := by unfold Both; infer_instance

def omissions (k : Fin q) (U : Finset (Fin q)) (h r : Bool) :=
  if Both k U h r then takeOne (leftZeros k U) ∪ takeOne (rightZeros k U)
  else takeOne U

def internal (k : Fin q) (B : Fin q → Bool) (h r : Bool) :=
  use (zeros B) (omissions k (zeros B) h r)

def firstExit (h r : Bool) : ℕ := if h then 1 else if r then 0 else 2
def cash (h r : Bool) := firstExit h r + r.toNat

lemma exit_bits (h r : Bool) : firstExit h r % 2 = h.toNat ∧
    r.toNat % 2 = r.toNat ∧ 1 ≤ cash h r ∧ cash h r ≤ 2 := by
  cases h <;> cases r <;> decide

lemma omissions_sub (k : Fin q) (U : Finset (Fin q)) (h r : Bool) :
    omissions k U h r ⊆ U := by
  unfold omissions
  split
  · exact union_subset (Subset.trans (takeOne_sub _) (filter_subset _ _))
      (Subset.trans (takeOne_sub _) (filter_subset _ _))
  · exact takeOne_sub _

lemma omissions_card (k : Fin q) (U : Finset (Fin q)) (h r : Bool) :
    (omissions k U h r).card = if Both k U h r then 2 else if U.Nonempty then 1 else 0 := by
  unfold omissions
  split
  · next hboth =>
    have hd : Disjoint (takeOne (leftZeros k U)) (takeOne (rightZeros k U)) := by
      intro A ha hb e he
      exact (not_lt.mpr (mem_filter.mp (takeOne_sub _ (hb he))).2
        (mem_filter.mp (takeOne_sub _ (ha he))).2).elim
    rw [card_union_of_disjoint hd,takeOne_card,takeOne_card,
      ite_eq_left hboth.2.2.1,ite_eq_left hboth.2.2.2]
  · exact takeOne_card _

lemma omission_side {U : Finset (Fin q)} {h r : Bool} {e f : Fin q}
    (he : e ∈ omissions k U h r) (hf : f ∈ omissions k U h r)
    (hside : e < k ↔ f < k) : e = f := by
  unfold omissions at he hf
  by_cases hb : Both k U h r <;> simp only [hb, ite_true, ite_false] at he hf
  · rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact card_le_one.mp (takeOne_le _) e he f hf
    · exact (not_lt.mpr (mem_filter.mp (takeOne_sub _ hf)).2
        (hside.mp (mem_filter.mp (takeOne_sub _ he)).2)).elim
    · exact (not_lt.mpr (mem_filter.mp (takeOne_sub _ he)).2
        (hside.mpr (mem_filter.mp (takeOne_sub _ hf)).2)).elim
    · exact card_le_one.mp (takeOne_le _) e he f hf
  · exact card_le_one.mp (takeOne_le _) e he f hf

/-- If both sites are outside the shore, there are two boundary edges
on the same arc. Thus the two omissions cannot isolate the shore. -/
lemma two_same_arc [NeZero q] (S : Finset (Fin q)) (hne : S.Nonempty)
    (hz : 0 ∉ S) (hk : k ∉ S) :
    ∃ e f : Fin q, e < f ∧ (e < k ↔ f < k) ∧ e ∉ S ∧
      finRotate q e ∈ S ∧ f ∈ S ∧ finRotate q f ∉ S := by
  by_cases hl : (S.filter (· < k)).Nonempty
  · obtain ⟨e,f,hef,he,he',hf,hf'⟩ := two_steps (S.filter (· < k)) hl
      (fun h => hz (mem_filter.mp h).1)
    have hfk := (mem_filter.mp hf).2
    have hek := hef.trans hfk
    refine ⟨e,f,hef,iff_of_true hek hfk,fun h => he (mem_filter.mpr ⟨h,hek⟩),
      (mem_filter.mp he').1,(mem_filter.mp hf).1,?_⟩
    intro h
    have hle : finRotate q f ≤ k := by
      rw [Fin.le_def,step_val]
      split <;> omega
    have hne' : finRotate q f ≠ k := ne_of_mem_of_not_mem h hk
    exact hf' (mem_filter.mpr ⟨h,lt_of_le_of_ne hle hne'⟩)
  · obtain ⟨e,f,hef,he,he',hf,hf'⟩ := two_steps S hne hz
    have hgt (i : Fin q) (hi : i ∈ S) : k < i :=
      lt_of_le_of_ne (le_of_not_gt fun h => hl ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
        (ne_of_mem_of_not_mem hi hk).symm
    have hek : ¬ e < k := by
      have h := hgt _ he'
      rw [Fin.lt_def,step_val] at h
      split at h <;> omega
    exact ⟨e,f,hef,iff_of_false hek (hgt _ hf).not_gt,he,he',hf,hf'⟩

/-- Each nonempty shore has a positive boundary or a used outgoing edge. -/
def Reaches [NeZero q] (k : Fin q) (m : Fin q → ℕ) (h r : Bool) : Prop :=
  ∀ S : Finset (Fin q), S.Nonempty → 0 < cut (physical m) S ∨
    (0 ∈ S ∧ 0 < firstExit h r) ∨ (k ∈ S ∧ 0 < r.toNat)

lemma connected_reaches [NeZero q] (m : Fin q → ℕ) (hm : Connected m)
    (k : Fin q) (h r : Bool) : Reaches k m h r := by
  intro S hs
  by_cases hu : S = univ
  · subst S
    have hbound := (exit_bits h r).2.2.1
    unfold cash at hbound
    simp only [mem_univ,true_and]
    omega
  · exact Or.inl (hm S hs hu)

lemma internal_reaches [NeZero q] (k : Fin q) (B : Fin q → Bool) (h r : Bool) :
    Reaches k (internal k B h r) h r := by
  by_cases hb : Both k (zeros B) h r
  · intro S hs
    by_cases hz : 0 ∈ S
    · exact Or.inr (Or.inl ⟨hz,by simp [firstExit,hb.1]⟩)
    by_cases hk : k ∈ S
    · exact Or.inr (Or.inr ⟨hk,by simp [hb.2.1]⟩)
    obtain ⟨e,f,hef,hside,he,he',hf,hf'⟩ := two_same_arc S hs hz hk
    left
    by_cases h₀ : internal k B h r e = 0
    · have h₁ : internal k B h r f ≠ 0 := by
        intro h₁
        rw [internal,use_zero (omissions_sub _ _ _ _)] at h₀ h₁
        exact hef.ne (omission_side h₀ h₁ hside)
      exact cut_pos _ _ _ (Nat.pos_of_ne_zero h₁) (by tauto)
    · exact cut_pos _ _ _ (Nat.pos_of_ne_zero h₀) (by tauto)
  · apply connected_reaches
    apply connected_one
    intro e f
    simp only [internal,use_zero (takeOne_sub _),omissions,hb,ite_false]
    exact fun he hf => card_le_one.mp (takeOne_le _) e he f hf

theorem internal_matches (hq : 2 ≤ q) (k : Fin q) (B : Fin q → Bool) (h r : Bool) :
    Matches B (internal k B h r) := use_matches hq _ (Or.inl rfl)

/-- The two saturation tests used by the affine charging argument. The
bit z indicates that the specified cycle edge in the second arc is absent.
The bit t is the stem at the interior site in the first arc. -/
structure Tests (k : Fin q) (U : Finset (Fin q)) (r z t : Bool) : Prop where
  left : t → (leftZeros k U).Nonempty
  right : z → (rightZeros k U).Nonempty
  exit : z → r

/-- Integer form of the pointwise phi inequality in Lemma 6.1. -/
lemma phi {U : Finset (Fin q)} (h : Bool) {r z t : Bool} (ht : Tests k U r z t) :
    cash h r + 2*h.toNat + 2*z.toNat + 2*t.toNat ≤
      2*(omissions k U h r).card + 2 + h.toNat + r.toNat := by
  have h₀ : ¬ U.Nonempty → z = false ∧ t = false := by
    intro hn
    constructor
    · by_contra! hz
      exact hn ((ht.right (by simpa using hz)).mono (filter_subset _ _))
    · by_contra! ht'
      exact hn ((ht.left (by simpa using ht')).mono (filter_subset _ _))
  have h₁ : h = true → z = true → t = true → Both k U h r :=
    fun he hz ht' => ⟨he,ht.exit hz,ht.left ht',ht.right hz⟩
  have h₂ := ht.exit
  rw [omissions_card]
  cases h <;> cases r <;> cases z <;> cases t <;> split_ifs <;>
    first | decide | tauto

theorem two_exit_affine (B : Fin q → Bool) (h : Bool) {r z t : Bool}
    (ht : Tests k (zeros B) r z t) :
    length (physical (internal k B h r)) + cash h r ≤
      q + ((zeros B).card : ℝ) + 2 - h.toNat + r.toNat - 2*z.toNat - 2*t.toNat := by
  have hp : (cash h r:ℝ) + 2*h.toNat + 2*z.toNat + 2*t.toNat ≤
      2*(omissions k (zeros B) h r).card + 2 + h.toNat + r.toNat := by
    exact_mod_cast phi h ht
  rw [internal,use_length (omissions_sub _ _ _ _)]
  linarith

variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → Fin q → Bool}

def Marginal (p : I → ℝ) (b : I → Bool) (c : ℝ) : Prop :=
  (∑ i, if b i then p i else 0) = c

lemma marginal_real {b : I → Bool} {c : ℝ} (hm : Marginal p b c) :
    (∑ i, p i * (b i).toNat) = c := by
  refine Eq.trans (sum_congr rfl ?_) hm
  intro i _
  cases h : b i <;> simp

lemma missing_bit {b : I → Bool} (hs : ∑ i, p i = 1)
    (hm : Marginal p b (2/3)) : Marginal p (fun i => !(b i)) (1/3) := by
  have h : (∑ i, if b i then p i else 0) + (∑ i, if !(b i) then p i else 0) =
      ∑ i, p i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases h : b i <;> simp
  unfold Marginal at *
  linarith

/-- The local two-exit realization for the case with a third site. No
independence is needed, just the indicated bits and implications. -/
theorem two_exit_law [NeZero q] (hq : 4 ≤ q) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3)
    {h r z t : I → Bool} (hh : Marginal p h (2/3)) (hr : Marginal p r (2/3))
    (hz : Marginal p z (1/3)) (ht : Marginal p t (2/3))
    (hsat : ∀ i, Tests k (zeros (B i)) (r i) (z i) (t i)) :
    (∀ i, Reaches k (internal k (B i) (h i) (r i)) (h i) (r i) ∧
      Matches (B i) (internal k (B i) (h i) (r i))) ∧
    (∑ i, p i * (length (physical (internal k (B i) (h i) (r i))) + cash (h i) (r i))) ≤
      4 * (q:ℝ) / 3 := by
  refine ⟨fun i => ⟨internal_reaches _ _ _ _,internal_matches (by omega) _ _ _ _⟩,?_⟩
  calc
    _ ≤ ∑ i, p i * (q + ((zeros (B i)).card : ℝ) + 2 - (h i).toNat + (r i).toNat -
        2*(z i).toNat - 2*(t i).toNat) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (two_exit_affine _ _ (hsat i)) (hp i)
    _ = (∑ i, p i) * (q+2) + (∑ i, p i * ((zeros (B i)).card : ℝ)) -
        (∑ i, p i * (h i).toNat) + (∑ i, p i * (r i).toNat) -
        2*(∑ i, p i * (z i).toNat) - 2*(∑ i, p i * (t i).toNat) := by
      rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,
        ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [hs,mean_zeros hs hm,marginal_real hh,marginal_real hr,marginal_real hz,marginal_real ht]
      ring

end Gap.Circle
