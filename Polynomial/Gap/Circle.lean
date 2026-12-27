import Gap.Round

/-!
# Ordinary circle realization (Section 5)

Position i labels the edge from i to i+1 modulo q. Complementing all
bits preserves the required parity at every site. Use whichever bit
pattern has fewer zeros, double its zeros, and omit one such doubled
edge if it exists. This is the circle construction of BSS, Lemma 5.7.
-/

noncomputable section
namespace Gap.Circle
open Finset Labelled

variable {q : ℕ}

/-- The physical multiset on the q positions. -/
def physical (m : Fin q → ℕ) := matrix id (finRotate q) m

def Connected (m : Fin q → ℕ) : Prop :=
  ∀ S : Finset (Fin q), S.Nonempty → S ≠ univ → 0 < cut (physical m) S

def Matches (B : Fin q → Bool) (m : Fin q → ℕ) : Prop :=
  ∀ v, deg (physical m) v % 2 =
    ((inc id (finRotate q) v).filter fun e => B e).card % 2

lemma step_val (e : Fin q) :
    (finRotate q e).val = if e.val+1 = q then 0 else e.val+1 := by
  cases q with
  | zero => exact e.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs <;> simp_all [← Fin.val_inj]

lemma loopless (hq : 2 ≤ q) (e : Fin q) : e ≠ finRotate q e := by
  intro h
  have h' := congrArg Fin.val h
  rw [step_val] at h'
  split at h' <;> omega

lemma prev_ne (hq : 2 ≤ q) (v : Fin q) : v ≠ (finRotate q).symm v := by
  intro h
  exact loopless hq v ((finRotate q).eq_symm_apply.mp h).symm

lemma inc_pair (v : Fin q) : inc id (finRotate q) v = {v,(finRotate q).symm v} := by
  ext e
  simp only [inc,mem_filter,mem_univ,true_and,id_eq,mem_insert,mem_singleton,
    Equiv.eq_symm_apply]

lemma degree (hq : 2 ≤ q) (m : Fin q → ℕ) (v : Fin q) :
    deg (physical m) v = m v + m ((finRotate q).symm v) := by
  rw [physical,matrix_degree id (finRotate q) m (loopless hq),inc_pair,
    sum_insert (by simpa using prev_ne hq v),sum_singleton]

lemma support {G : SimpleGraph (Fin q)} (hG : ∀ e, G.Adj e (finRotate q e))
    (m : Fin q → ℕ) (i j : Fin q) (h : ¬G.Adj i j) : physical m i j = 0 := by
  unfold physical matrix
  apply sum_eq_zero
  intro e _
  have h1 := hG e
  have h2 := h1.symm
  simp only [id_eq]
  split_ifs <;> grind

lemma cut_pos (m : Fin q → ℕ) (S : Finset (Fin q)) (e : Fin q)
    (hp : 0 < m e) (he : ¬(e ∈ S ↔ finRotate q e ∈ S)) :
    0 < cut (physical m) S := by
  have hm : 0 < physical m e (finRotate q e) := matrix_uses id _ _ _ hp
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  by_cases hi : e ∈ S
  · exact ⟨e,hi,sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨_,mem_compl.mpr (fun h => he (iff_of_true hi h)),hm⟩⟩
  · have hj : finRotate q e ∈ S := by tauto
    refine ⟨_,hj,sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,mem_compl.mpr hi,?_⟩⟩
    rw [physical,matrix_symm]
    exact hm

/-- A shore avoiding zero has two distinct boundary steps. -/
lemma two_steps [NeZero q] (S : Finset (Fin q)) (hne : S.Nonempty) (hz : 0 ∉ S) :
    ∃ e f : Fin q, e < f ∧ e ∉ S ∧ finRotate q e ∈ S ∧ f ∈ S ∧ finRotate q f ∉ S := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image S id hne
  obtain ⟨j,hj,hmax⟩ := exists_max_image S id hne
  have hi0 : i ≠ 0 := ne_of_mem_of_not_mem hi hz
  have hl := (finRotate_symm_lt_iff_ne_zero i).mpr hi0
  refine ⟨(finRotate q).symm i,j,hl.trans_le (hmax i hi),?_,by simpa using hi,hj,?_⟩
  · exact fun h => hl.not_ge (hmin _ h)
  · intro h
    have hh : finRotate q j ≤ j := hmax _ h
    have he : finRotate q j = 0 := by
      rw [← Fin.val_inj,Fin.val_zero,step_val]
      rw [Fin.le_def,step_val] at hh
      split_ifs at * <;> omega
    exact hz (he ▸ h)

lemma connected_one [NeZero q] (m : Fin q → ℕ)
    (h : ∀ e f, m e = 0 → m f = 0 → e = f) : Connected m := by
  intro S hn hu
  have one (T : Finset (Fin q)) (ht : T.Nonempty) (hz : 0 ∉ T) :
      ∃ e, 0 < m e ∧ ¬(e ∈ T ↔ finRotate q e ∈ T) := by
    obtain ⟨e,f,hef,he,he',hf,hf'⟩ := two_steps T ht hz
    by_cases h₀ : m e = 0
    · exact ⟨f,Nat.pos_of_ne_zero (fun hh => hef.ne (h e f h₀ hh)),by tauto⟩
    · exact ⟨e,Nat.pos_of_ne_zero h₀,by tauto⟩
  by_cases hz : 0 ∈ S
  · obtain ⟨e,hp,he⟩ := one Sᶜ (by rw [← ne_empty_iff_nonempty]; simpa using hu)
      (by simpa using hz)
    exact cut_pos m S e hp (by simp only [mem_compl] at he; tauto)
  · obtain ⟨e,hp,he⟩ := one S hn hz
    exact cut_pos m S e hp he

def zeros (B : Fin q → Bool) : Finset (Fin q) := univ.filter fun e => ¬ B e

def takeOne (A : Finset (Fin q)) : Finset (Fin q) :=
  if h : A.Nonempty then {h.choose} else ∅

lemma takeOne_sub (A : Finset (Fin q)) : takeOne A ⊆ A := by
  unfold takeOne
  split
  · next h => exact singleton_subset_iff.mpr h.choose_spec
  · exact empty_subset _

lemma takeOne_card (A : Finset (Fin q)) :
    (takeOne A).card = if A.Nonempty then 1 else 0 := by
  unfold takeOne
  split <;> simp_all

lemma takeOne_le (A : Finset (Fin q)) : (takeOne A).card ≤ 1 := by
  rw [takeOne_card]
  split <;> omega

/-- A is the set of zeros after any complementation. D is the set of
omissions, always chosen inside A. -/
def use (A D : Finset (Fin q)) (e : Fin q) : ℕ :=
  if e ∈ A then if e ∈ D then 0 else 2 else 1

lemma use_zero {A D : Finset (Fin q)} (hD : D ⊆ A) (e : Fin q) :
    use A D e = 0 ↔ e ∈ D := by
  have he : e ∈ D → e ∈ A := fun h => hD h
  unfold use
  split_ifs <;> simp_all

lemma use_matches (hq : 2 ≤ q) {B : Fin q → Bool} {A : Finset (Fin q)}
    (D : Finset (Fin q)) (hA : A = zeros B ∨ A = (zeros B)ᶜ) :
    Matches B (use A D) := by
  intro v
  rw [degree hq,inc_pair,card_filter,sum_insert (by simpa using prev_ne hq v),sum_singleton]
  rcases hA with rfl|rfl <;>
    simp only [use,zeros,mem_compl,mem_filter,mem_univ,true_and,not_not] <;>
    split_ifs <;> decide

lemma use_length {A D : Finset (Fin q)} (hD : D ⊆ A) :
    length (physical (use A D)) = q + (A.card:ℝ) - 2*D.card := by
  rw [physical,matrix_length,eq_sub_iff_add_eq]
  have he (e : Fin q) : (use A D e : ℝ) + (if e ∈ D then 2 else 0) =
      1 + (if e ∈ A then 1 else 0) := by
    have : e ∈ D → e ∈ A := fun h => hD h
    unfold use
    split_ifs <;> norm_num; tauto
  have h := congrArg (fun g : Fin q → ℝ => ∑ e, g e) (funext he)
  simpa [sum_add_distrib,mul_comm] using h

def select (B : Fin q → Bool) :=
  if 2 * (zeros B).card ≤ q then zeros B else (zeros B)ᶜ

def ordinary (B : Fin q → Bool) := use (select B) (takeOne (select B))

lemma ordinary_connected [NeZero q] (B : Fin q → Bool) : Connected (ordinary B) := by
  apply connected_one
  intro e f
  simp only [ordinary,use_zero (takeOne_sub _)]
  exact fun he hf => card_le_one.mp (takeOne_le _) e he f hf

lemma ordinary_matches (hq : 2 ≤ q) (B : Fin q → Bool) : Matches B (ordinary B) := by
  apply use_matches hq
  unfold select
  split <;> tauto

lemma select_card (B : Fin q → Bool) : (select B).card = min (zeros B).card (q - (zeros B).card) := by
  unfold select
  split
  · have := card_le_univ (zeros B)
    rw [Fintype.card_fin] at this
    omega
  · rw [card_compl,Fintype.card_fin]
    omega

lemma ordinary_cost (B : Fin q → Bool) :
    length (physical (ordinary B)) =
      q + ((min (zeros B).card (q - (zeros B).card) : ℕ):ℝ) -
      2 * (if (select B).Nonempty then 1 else 0) := by
  rw [ordinary,use_length (takeOne_sub _),takeOne_card,select_card]
  split <;> simp

lemma zeros_le (B : Fin q → Bool) : (zeros B).card ≤ q := by
  simpa using card_le_univ (zeros B)

lemma triangle_cost (B : Fin 3 → Bool) : length (physical (ordinary B)) ≤ 3 := by
  rw [ordinary_cost]
  have le : min (zeros B).card (3 - (zeros B).card) ≤ 1 := by omega
  split
  · have hl : ((min (zeros B).card (3 - (zeros B).card) : ℕ):ℝ) ≤ 1 := by exact_mod_cast le
    push_cast at hl ⊢
    linarith
  · next h =>
    have he : (select B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    rw [select_card] at he
    norm_num [he]

theorem affine (hq : 4 ≤ q) (B : Fin q → Bool) :
    length (physical (ordinary B)) ≤ q + (1 - 4 / (q:ℝ)) * (zeros B).card := by
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  rw [ordinary_cost]
  have hle : ((zeros B).card : ℝ) ≤ q := by exact_mod_cast zeros_le B
  split
  · rcases le_total (zeros B).card (q - (zeros B).card) with hj|hj
    · have hh : 2 * ((zeros B).card:ℝ) ≤ q := by
        exact_mod_cast (show 2 * (zeros B).card ≤ q by have := zeros_le B; omega)
      rw [min_eq_left hj]
      field_simp
      linarith
    · have hh : (q:ℝ) ≤ 2 * ((zeros B).card:ℝ) := by
        exact_mod_cast (show q ≤ 2 * (zeros B).card by omega)
      rw [min_eq_right hj,Nat.cast_sub (zeros_le B)]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (q:ℝ)-2 by linarith)]
  · next h =>
    have he : (select B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    rw [select_card] at he
    rw [he]
    have hle' : 4 / (q:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have t := mul_nonneg (sub_nonneg.mpr hle') (Nat.cast_nonneg (α:=ℝ) (zeros B).card)
    push_cast
    linarith

variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → Fin q → Bool}

lemma mean_zeros (hs : ∑ i, p i = 1)
    (hm : ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3) :
    (∑ i, p i * ((zeros (B i)).card : ℝ)) = q / 3 := by
  have he (i : I) : p i * ((zeros (B i)).card : ℝ) =
      ∑ e, (p i - if B i e then p i else 0) := by
    simp only [zeros,card_filter,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    cases h : B i e <;> simp
  simp_rw [he]
  rw [sum_comm]
  simp [sum_sub_distrib,hs,hm]
  ring

/-- The same realization is used pointwise for every finite joint law.
No independence hypotheses on the circle bits are needed. -/
theorem ordinary_law (hq : 4 ≤ q) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3) :
    (∀ i, Connected (ordinary (B i)) ∧ Matches (B i) (ordinary (B i))) ∧
    (∑ i, p i * length (physical (ordinary (B i)))) ≤ 4 * ((q:ℝ) - 1) / 3 := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨fun i => ⟨ordinary_connected _,ordinary_matches (by omega) _⟩,?_⟩
  calc
    _ ≤ ∑ i, p i * (q + (1 - 4 / (q:ℝ)) * (zeros (B i)).card) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (affine hq _) (hp i)
    _ = (∑ i, p i) * q + (1 - 4 / (q:ℝ)) * ∑ i, p i * (zeros (B i)).card := by
      rw [sum_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [hs,mean_zeros hs hm]
      have h : (q:ℝ) ≠ 0 := by positivity
      field_simp
      ring

end Gap.Circle
