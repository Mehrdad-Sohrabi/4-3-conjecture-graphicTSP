import Gap.CircleExits

/-!
# Connected realizations for two or three sites

A gate bit prescribes either no odds or one prescribed pair of odds.
Use the complementary arc once and double all but one edge of the
chosen arc in the latter case. This works in either cyclic direction.
Sections 6 and 7 use this with a short arc or with consecutive ports.
-/

noncomputable section
namespace Gap.Circle
open Finset Labelled
variable {q : ℕ} {a b : Fin q}

def arc (a b : Fin q) : Finset (Fin q) :=
  if a < b then Ico a b else (Ico b a)ᶜ

def gateSet (a b : Fin q) (w : Bool) := if w then arc a b else ∅

def gate (a b : Fin q) (w : Bool) :=
  use (gateSet a b w) (takeOne (gateSet a b w))

def PairParity (a b : Fin q) (w : Bool) (m : Fin q → ℕ) : Prop :=
  ∀ v, deg (physical m) v % 2 = if v = a ∨ v = b then w.toNat else 0

lemma arc_nonempty (a b : Fin q) : (arc a b).Nonempty := by
  refine ⟨a,?_⟩
  unfold arc
  split <;> simp_all

lemma prev_val (v : Fin q) :
    ((finRotate q).symm v).val = if v.val = 0 then q - 1 else v.val - 1 := by
  have h := step_val ((finRotate q).symm v)
  rw [Equiv.apply_symm_apply] at h
  split at h <;> split <;> omega

lemma use_parity {A D : Finset (Fin q)} (v : Fin q) :
    use A D v % 2 = if v ∈ A then 0 else 1 := by
  unfold use
  split_ifs <;> decide

theorem gate_connected [NeZero q] (a b : Fin q) (w : Bool) : Connected (gate a b w) := by
  apply connected_one
  intro e f
  simp only [gate,use_zero (takeOne_sub _)]
  exact fun he hf => card_le_one.mp (takeOne_le _) e he f hf

theorem gate_parity (hne : a ≠ b) (w : Bool) : PairParity a b w (gate a b w) := by
  intro v
  have hq : 2 ≤ q := by omega
  rw [degree hq,Nat.add_mod,gate,use_parity,use_parity]
  cases w with
  | false => simp [gateSet]
  | true =>
    simp only [gateSet,ite_true,Bool.toNat_true]
    unfold arc
    split <;> simp only [mem_compl,mem_Ico,Fin.le_def,Fin.lt_def,prev_val] <;>
      split_ifs <;> omega

theorem gate_cost (a b : Fin q) (w : Bool) : length (physical (gate a b w)) =
    q + (((arc a b).card : ℝ)-2) * w.toNat := by
  rw [gate,use_length (takeOne_sub _),takeOne_card]
  cases w <;> simp [gateSet,arc_nonempty]
  ring

variable {I : Type} [Fintype I] {p : I → ℝ} {W : I → Bool}

theorem gate_mean (hs : ∑ i, p i = 1) (hw : Marginal p W (2/3)) (a b : Fin q) :
    (∑ i, p i * length (physical (gate a b (W i)))) =
      q + (((arc a b).card : ℝ)-2) * (2/3) := by
  calc
    _ = (∑ i, p i) * q + (((arc a b).card : ℝ)-2) * (∑ i, p i * (W i).toNat) := by
      rw [sum_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [gate_cost]; ring
    _ = _ := by rw [hs,marginal_real hw,one_mul]

/-- A close pair in Section 7 can always afford two exits, even when one
has to be doubled because neither was selected. -/
theorem close_law (hd : 2 * (arc a b).card + 2 ≤ q)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hw : Marginal p W (2/3))
    (h r : I → Bool) :
    (∑ i, p i * (length (physical (gate a b (W i))) + cash (h i) (r i))) ≤
      4*(q:ℝ)/3 := by
  have hle : 2 * ((arc a b).card:ℝ) + 2 ≤ q := by exact_mod_cast hd
  simp only [mul_add, sum_add_distrib, gate_mean hs hw]
  have hcash : (∑ i, p i * (cash (h i) (r i) : ℝ)) ≤ (∑ i, p i) * 2 := by
    rw [sum_mul]
    apply sum_le_sum
    exact fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (exit_bits (h i) (r i)).2.2.2) (hp i)
  rw [hs] at hcash
  linarith

/-- In the two-site case of Section 6 the active pair may be rarer than
its witness bit. Negative savings can be discarded to handle both cases. -/
theorem short_law (hq : 4 ≤ q) (hd : 2 * (arc a b).card ≤ q)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hw : Marginal p W (2/3))
    {h r g : I → Bool} (hh : Marginal p h (2/3)) (hr : Marginal p r (2/3))
    (hg : ∀ i, g i → W i) (hc : ∀ i, h i ∨ r i) :
    (∑ i, p i * (length (physical (gate a b (g i))) + cash (h i) (r i))) ≤
      4*(q:ℝ)/3 := by
  let L := max 0 (((arc a b).card : ℝ) - 2)
  have hle : 2 * ((arc a b).card:ℝ) ≤ q := by exact_mod_cast hd
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hl : L ≤ ((q:ℝ)-4)/2 := max_le (by linarith) (by linarith)
  have hc' (i : I) : cash (h i) (r i) = (h i).toNat + (r i).toNat := by
    have ht := hc i
    cases hi : h i <;> cases ri : r i <;> simp_all [cash, firstExit]
  have hm (i : I) : length (physical (gate a b (g i))) + cash (h i) (r i) ≤
      q + L * (W i).toNat + (h i).toNat + (r i).toNat := by
    rw [gate_cost,hc',Nat.cast_add,← add_assoc]
    apply add_le_add_left
    apply add_le_add_left
    apply add_le_add_right
    have hg' : ((g i).toNat : ℝ) ≤ (W i).toNat := by
      have ht := hg i
      cases gi : g i <;> cases wi : W i <;> simp_all
    exact mul_le_mul (le_max_right _ _) hg' (by positivity) (le_max_left _ _)
  calc
    _ ≤ ∑ i, p i * (q + L * (W i).toNat + (h i).toNat + (r i).toNat) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hp i)
    _ = (∑ i, p i) * q + L * (∑ i, p i * (W i).toNat) +
         (∑ i, p i * (h i).toNat) + (∑ i, p i * (r i).toNat) := by
      rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [hs,marginal_real hw,marginal_real hh,marginal_real hr]
      linarith

/-- The three-spoke construction of Section 7. The omitted spoke selects
the opposite arc as the set of edges to double, with one omitted. -/
def ports (a b c : Fin q) (u v : Bool) :=
  if !u then gate b c true else if !v then gate c a true else gate a b true

def Saturated (u v w : Bool) : Prop := u.toNat + v.toNat + w.toNat = 2

lemma cases_sat {u v w : Bool} (hs : Saturated u v w) :
    (u = false ∧ v = true ∧ w = true) ∨ (u = true ∧ v = false ∧ w = true) ∨
    (u = true ∧ v = true ∧ w = false) := by
  cases u <;> cases v <;> cases w <;> simp_all [Saturated]

lemma arc_total {c : Fin q} (hab : a < b) (hbc : b < c) :
    (arc a b).card + (arc b c).card + (arc c a).card = q := by
  simp only [arc,hab,hbc,(hab.trans hbc).not_gt,ite_true,ite_false,
    card_compl,Fintype.card_fin,Fin.card_Ico]
  omega

lemma ports_cost {c : Fin q} {u v w : Bool} (hs : Saturated u v w) :
    length (physical (ports a b c u v)) =
      (q:ℝ) - 2 + (if u then 0 else ((arc b c).card:ℝ)) +
      (if v then 0 else ((arc c a).card:ℝ)) + (if w then 0 else ((arc a b).card:ℝ)) := by
  rcases cases_sat hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp [ports,gate_cost] <;> ring

theorem three_sites {c : Fin q} [NeZero q] (hab : a < b) (hbc : b < c)
    {u v w : Bool} (hs : Saturated u v w) :
    Connected (ports a b c u v) ∧ ∀ i, deg (physical (ports a b c u v)) i % 2 =
      if (i = a ∧ u) ∨ (i = b ∧ v) ∨ (i = c ∧ w) then 1 else 0 := by
  constructor
  · unfold ports
    split_ifs <;> apply gate_connected
  · intro i
    rcases cases_sat hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · simpa [ports] using gate_parity hbc.ne true i
    · simpa [ports,or_comm] using gate_parity (hab.trans hbc).ne.symm true i
    · simpa [ports] using gate_parity hab.ne true i

lemma unused_mean {u : I → Bool} (hs : ∑ i, p i = 1) (hu : Marginal p u (2/3)) (d : ℝ) :
    (∑ i, p i * (if u i then 0 else d)) = d / 3 := by
  have h := missing_bit hs hu
  unfold Marginal at h
  calc
    _ = (∑ i, if !(u i) then p i else 0) * d := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      cases h' : u i <;> simp
    _ = _ := by rw [h]; ring

theorem three_site_mean {c : Fin q} (hab : a < b) (hbc : b < c)
    (hs : ∑ i, p i = 1) {u v w : I → Bool}
    (hu : Marginal p u (2/3)) (hv : Marginal p v (2/3)) (hw : Marginal p w (2/3))
    (hsat : ∀ i, Saturated (u i) (v i) (w i)) :
    (∑ i, p i * length (physical (ports a b c (u i) (v i)))) = 4 * (q:ℝ)/3 - 2 := by
  simp_rw [ports_cost (hsat _), mul_add, sum_add_distrib]
  rw [unused_mean hs hu,unused_mean hs hv,unused_mean hs hw,← sum_mul,hs]
  have h : ((arc a b).card:ℝ) + (arc b c).card + (arc c a).card = q := by
    exact_mod_cast arc_total hab hbc
  linarith

end Gap.Circle
