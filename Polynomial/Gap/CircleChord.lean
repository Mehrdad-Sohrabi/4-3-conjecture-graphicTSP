import Gap.CircleGate

/-!
# A chord joining the interiors of two arcs (Section 7)

The exits are 0 and k. The chord joins x to y, with 0 < x < k < y.
Use the chord once and choose the cheaper of the two 0-k paths through
it. The two unused intervals are doubled except for one edge each.
-/

noncomputable section
namespace Gap.Circle
open Finset Labelled
variable {q : ℕ} [NeZero q] {x k y : Fin q}

def chordSet (x k y : Fin q) := Iio x ∪ Ico k y

def chosen (x k y : Fin q) (r : Bool) :=
  if r then chordSet x k y else (chordSet x k y)ᶜ

def omitPair (x y : Fin q) (r : Bool) : Finset (Fin q) :=
  if r then {(finRotate q).symm x,(finRotate q).symm y} else {x,y}

def steps (x k y : Fin q) (r : Bool) := use (chosen x k y r) (omitPair x y r)

def link (x y : Fin q) :=
  matrix (fun _ : Unit => x) (fun _ => y) (fun _ => 1)

def withChord (x k y : Fin q) (r : Bool) :=
  fun i j => physical (steps x k y r) i j + link x y i j

variable (hx : 0 < x) (hxk : x < k) (hky : k < y)

omit [NeZero q] in
lemma chosen_mem (v : Fin q) : v ∈ chordSet x k y ↔ v < x ∨ k ≤ v ∧ v < y := by
  simp [chordSet]

include hx hxk hky

lemma omit_sub (r : Bool) : omitPair x y r ⊆ chosen x k y r := by
  intro v hv
  cases r <;> simp only [omitPair,chosen,mem_insert,mem_singleton,mem_compl,chosen_mem,
    Bool.false_eq_true,ite_true,ite_false] at hv ⊢ <;>
    rcases hv with rfl|rfl <;> simp only [Fin.lt_def,Fin.le_def,prev_val] <;>
    first | omega | split <;> omega

omit [NeZero q] hx in
lemma omit_card (r : Bool) : (omitPair x y r).card = 2 := by
  have hne := (hxk.trans hky).ne
  cases r
  · exact card_pair hne
  · exact card_pair ((finRotate q).symm.injective.ne hne)

lemma omission_order (r : Bool) (e f : Fin q) (hef : e < f)
    (he : steps x k y r e = 0) (hf : steps x k y r f = 0) :
    (x = e ∧ y = f) ∨ (x = finRotate q e ∧ y = finRotate q f) := by
  rw [steps,use_zero (omit_sub hx hxk hky r)] at he hf
  cases r <;> simp only [omitPair,mem_insert,mem_singleton,Bool.false_eq_true,
    ite_true,ite_false] at he hf
  · left
    omega
  · right
    have hp : (finRotate q).symm x < (finRotate q).symm y := by
      rw [Fin.lt_def,prev_val,prev_val]
      split_ifs <;> omega
    have h₁ : e = (finRotate q).symm x := by omega
    have h₂ : f = (finRotate q).symm y := by omega
    rw [h₁,h₂,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ⟨rfl,rfl⟩

lemma chord_connected (r : Bool) (S : Finset (Fin q))
    (hne : S.Nonempty) (hS : S ≠ univ) : 0 < cut (withChord x k y r) S := by
  let m := withChord x k y r
  have sym (i j : Fin q) : m i j = m j i :=
    congrArg₂ (· + ·) (matrix_symm _ _ _ i j) (matrix_symm _ _ _ i j)
  by_contra! h
  have same (i j : Fin q) (hij : 0 < m i j) : i ∈ S ↔ j ∈ S := by
    have go (i j : Fin q) (hi : i ∈ S) (hp : 0 < m i j) : j ∈ S := by
      by_contra hj
      exact (not_lt.mpr h) (sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨i,hi,sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_compl.mpr hj,hp⟩⟩)
    exact ⟨fun hi => go i j hi hij, fun hj => go j i hj (by rwa [sym])⟩
  have key (T : Finset (Fin q)) (ht : T.Nonempty) (hz : 0 ∉ T)
      (hs : ∀ i j, 0 < m i j → (i ∈ T ↔ j ∈ T)) : False := by
    obtain ⟨e,f,hef,he,he',hf,hf'⟩ := two_steps T ht hz
    have hstep (i : Fin q) (hi : steps x k y r i ≠ 0) :
        i ∈ T ↔ finRotate q i ∈ T := hs i _ (Nat.add_pos_left
          (matrix_uses id (finRotate q) _ i (Nat.pos_of_ne_zero hi)) _)
    have hxy : x ∈ T ↔ y ∈ T := hs x y (Nat.add_pos_right _
      (matrix_uses (fun _ : Unit => x) (fun _ => y) (fun _ => 1) () (by decide)))
    have hz₁ : steps x k y r e = 0 := by
      by_contra hn
      exact he ((hstep e hn).mpr he')
    have hz₂ : steps x k y r f = 0 := by
      by_contra hn
      exact hf' ((hstep f hn).mp hf)
    rcases omission_order hx hxk hky r e f hef hz₁ hz₂ with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b] at hxy <;> tauto
  by_cases hz : 0 ∈ S
  · apply key Sᶜ (by rw [← ne_empty_iff_nonempty]; simpa using hS) (by simpa using hz)
    intro i j hij
    simp only [mem_compl]
    exact not_congr (same i j hij)
  · exact key S hne hz same

lemma boundary_change (v : Fin q) (r : Bool) :
    (v ∈ chosen x k y r ↔ (finRotate q).symm v ∉ chosen x k y r) ↔
      v = 0 ∨ v = x ∨ v = k ∨ v = y := by
  have hzero : (0 : Fin q).val = 0 := Fin.val_zero q
  cases r <;> simp only [chosen,ite_true,ite_false,Bool.false_eq_true,mem_compl,chosen_mem,
    Fin.lt_def,Fin.le_def,prev_val] <;> split <;> omega

lemma steps_parity (v : Fin q) (r : Bool) :
    deg (physical (steps x k y r)) v % 2 =
      if v = 0 ∨ v = x ∨ v = k ∨ v = y then 1 else 0 := by
  have hq : 2 ≤ q := by omega
  rw [degree hq,Nat.add_mod,steps,use_parity,use_parity]
  have h := boundary_change hx hxk hky v r
  split_ifs <;> first | decide | tauto

lemma chord_parity (v : Fin q) (r : Bool) :
    deg (withChord x k y r) v % 2 = if v = 0 ∨ v = k then 1 else 0 := by
  have hl : deg (link x y) v = if v = x ∨ v = y then 1 else 0 := by
    rw [link,matrix_degree _ _ _ (fun _ => (hxk.trans hky).ne)]
    simp [inc,eq_comm]
    split <;> simp
  have hg : deg (withChord x k y r) v = deg (physical (steps x k y r)) v + deg (link x y) v :=
    sum_add_distrib
  rw [hg,hl,Nat.add_mod,steps_parity hx hxk hky]
  split_ifs <;> omega

lemma chord_cost (r : Bool) :
    length (withChord x k y r) = q + ((chosen x k y r).card:ℝ) - 3 := by
  have add : length (withChord x k y r) =
      length (physical (steps x k y r)) + length (link x y) := by
    simp only [length,withChord,deg,sum_add_distrib,Nat.cast_add,add_div]
  rw [add,steps,use_length (omit_sub hx hxk hky r),omit_card hxk hky r,link,matrix_length]
  simp
  ring

/-- Select the direction which leaves fewer steps off the single path. -/
def cheaper (x k y : Fin q) : Bool := decide (2 * (chordSet x k y).card ≤ q)

lemma chord_short :
    2 * length (withChord x k y (cheaper x k y)) ≤ 3 * (q:ℝ) - 6 := by
  have hle : 2 * (chosen x k y (cheaper x k y)).card ≤ q := by
    by_cases h : 2 * (chordSet x k y).card ≤ q
    · simp [chosen,cheaper,h]
    · simp [chosen,cheaper,h,card_compl]
      omega
  have h : 2 * ((chosen x k y (cheaper x k y)).card:ℝ) ≤ q := by exact_mod_cast hle
  rw [chord_cost hx hxk hky]
  linarith

/-- Internal edges in the two states of the parity gate. -/
def chordGate (x k y : Fin q) (w : Bool) :=
  if w then withChord x k y (cheaper x k y) else physical (gate 0 k false)

theorem chordGate_spec (w : Bool) {G : SimpleGraph (Fin q)}
    (hG : ∀ e, G.Adj e (finRotate q e)) (hxy : G.Adj x y) :
    (∀ i j, chordGate x k y w i j = chordGate x k y w j i) ∧
    (∀ i j, ¬ G.Adj i j → chordGate x k y w i j = 0) ∧
    (∀ S : Finset (Fin q), S.Nonempty → S ≠ univ → 0 < cut (chordGate x k y w) S) ∧
    ∀ i, deg (chordGate x k y w) i % 2 = if i = 0 ∨ i = k then w.toNat else 0 := by
  cases w
  · exact ⟨matrix_symm id (finRotate q) (gate 0 k false), support hG (gate 0 k false), gate_connected 0 k false,
      gate_parity (hx.trans hxk).ne _⟩
  · refine ⟨?_,?_,chord_connected hx hxk hky _,fun i => chord_parity hx hxk hky i _⟩
    · intro i j
      exact congrArg₂ (· + ·) (matrix_symm _ _ _ i j) (matrix_symm _ _ _ i j)
    · intro i j hij
      simp only [chordGate,ite_true,withChord,support hG _ i j hij,zero_add,link,matrix]
      have h' := hxy.symm
      apply sum_eq_zero
      intro e _
      split_ifs <;> grind

theorem chordGate_mean {I : Type} [Fintype I] {p : I → ℝ} {W : I → Bool}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hw : Marginal p W (2/3))
    (h r : I → Bool) :
    (∑ i, p i * (length (chordGate x k y (W i)) + cash (h i) (r i))) ≤
      4 * (q:ℝ) / 3 := by
  have ht (i : I) : length (chordGate x k y (W i)) + cash (h i) (r i) ≤
      q + 2 + ((q:ℝ)/2 - 3)*(W i).toNat := by
    have hc : (cash (h i) (r i):ℝ) ≤ 2 := by exact_mod_cast (exit_bits (h i) (r i)).2.2.2
    cases hi : W i
    · simp [chordGate,gate_cost]
      exact (exit_bits _ _).2.2.2
    · simp [chordGate]
      linarith [chord_short hx hxk hky]
  calc
    _ ≤ ∑ i, p i * (q + 2 + ((q:ℝ)/2 - 3)*(W i).toNat) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hp i)
    _ = (∑ i, p i) * (q + 2) + ((q:ℝ)/2 - 3) * (∑ i, p i * (W i).toNat) := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hs,marginal_real hw]; ring

end Gap.Circle
