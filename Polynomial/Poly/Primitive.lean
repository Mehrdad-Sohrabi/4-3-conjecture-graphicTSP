import Poly.MatchBits
import Poly.CoupleMean
import Poly.Schedule

/-! # Rational distributions at cubic leaves

The distinguished matching gets weight 1/6. The algorithm decomposes
the residual of mass 5/6 directly, so no numerical normalization or
duplicate elimination is required. The old odd rows of size three are
stars in a primitive kernel. The two algorithms use denominators 3 and 6.
-/
namespace Poly.Primitive
open Finset Coupling Matching
variable {E : Type} [DecidableEq E] {H : Matching.System E} {M : Finset E}

structure Cubic (H : Matching.System E) : Prop where
  degree : ∀ C, H.star C → C.card = 3
  bound : ∀ C, H.odd C → 3 ≤ C.card

def NoSmallShore (H : Matching.System E) : Prop :=
  ∀ C, H.odd C → C.card < 5 → H.star C

def thirds (E : Type) : Point E := ⟨fun _ => 1/3,1⟩

def remainder (M : Finset E) : Point E :=
  ⟨fun e => (2 - bit M e) / 6,5/6⟩

theorem thirds_scaled (E : Type) : Scaled 3 (thirds E) :=
  ⟨by decide,⟨3,by norm_num [thirds]⟩,fun e => ⟨1,by norm_num [thirds]⟩⟩

theorem remainder_scaled (M : Finset E) : Scaled 6 (remainder M) := by
  refine ⟨by decide,⟨5,by norm_num [remainder]⟩,fun e => ?_⟩
  by_cases he : e ∈ M
  · exact ⟨1,by norm_num [remainder,bit,he]⟩
  exact ⟨2,by norm_num [remainder,bit,he]⟩

omit [DecidableEq E] in
theorem cubic_point (hc : Cubic H) : Feasible H (thirds E) := by
  refine ⟨by simp [thirds], fun _ => by norm_num [thirds], ?_, ?_⟩
  · intro C hC
    norm_num [thirds,row,hc.degree C hC]
  intro C hC
  have h : (3:ℚ) ≤ C.card := by exact_mod_cast hc.bound C hC
  simp only [thirds,row,sum_const,nsmul_eq_mul]
  linarith

lemma residue (M C : Finset E) :
    row C (remainder M).r = (2*C.card - (hits M C : ℚ))/6 := by
  change ∑ e ∈ C, (2 - bit M e)/6 = _
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← row_bit M C]
  simp [row,mul_comm]

theorem valid_residual (hc : Cubic H) (hp : NoSmallShore H) (hm : Perfect H M) :
    Feasible H (remainder M) := by
  refine ⟨by norm_num [remainder],?_,?_,?_⟩
  · intro e
    simp only [remainder,bit]; split <;> norm_num
  · intro C hs
    rw [residue,hc.degree C hs,hm.star C hs]
    norm_num [remainder]
  · intro C ho
    rw [residue]
    by_cases hh : C.card < 5
    · have hs := hp C ho hh
      rw [hc.degree C hs,hm.star C hs]
      norm_num [remainder]
    have he : hits M C ≤ C.card := card_le_card inter_subset_left
    have h₁ : (5:ℚ) ≤ C.card := by exact_mod_cast le_of_not_gt hh
    have h₂ : (hits M C:ℚ) ≤ C.card := by exact_mod_cast he
    simp only [remainder]
    linarith

def insertSixth (M : Finset E) (p : Law (Finset E)) : Law (Finset E) :=
  ⟨p.den, ⟨M,p.den/6⟩ :: p.cells⟩

variable [Fintype E] {O : Oracle E}

def ordinary (O : Oracle E) := (decompose O (thirds E) 3).out

def distinguished (O : Oracle E) (M : Finset E) :=
  insertSixth M (decompose O (remainder M) 6).out

structure ListSpec (H : Matching.System E) (p : Law (Finset E)) : Prop where
  valid : Valid p
  perfect : ∀ z ∈ p.cells, Perfect H z.value
  third : ∀ e, 3 * Coupling.score (used e) p.cells = p.den
  rows : p.cells.length ≤ Fintype.card E + 2
  bits : p.den.size ≤ 3 + (Fintype.card E).size * (Fintype.card E + 1)

theorem ordinary_ok (ho : Correct H O) (hd : 1 ≤ Fintype.card E) (hc : Cubic H) :
    ListSpec H (ordinary O) := by
  have hz := decompose_ok ho hd (cubic_point hc) (thirds_scaled E)
  refine ⟨hz.valid rfl,hz.perfect,?_,hz.length.trans (by omega),hz.den_size.trans ?_⟩
  · intro e
    have hh := hz.marginal e
    unfold ordinary
    have h' : 3 * (Coupling.score (used e) (decompose O (thirds E) 3).out.cells : ℚ) =
        (decompose O (thirds E) 3).out.den := by rw [hh]; simp only [thirds]; ring
    exact_mod_cast h'
  · exact Nat.add_le_add_right (by decide) _

theorem distinguished_ok (ho : Correct H O) (hd : 1 ≤ Fintype.card E)
    (hc : Cubic H) (hp : NoSmallShore H) (hm : Perfect H M) :
    ListSpec H (distinguished O M) ∧
    ⟨M,(distinguished O M).den/6⟩ ∈ (distinguished O M).cells ∧
    6 * ((distinguished O M).den/6) = (distinguished O M).den := by
  let z := decompose O (remainder M) 6
  have hz : Decomposes H (remainder M) 6 (Fintype.card E+1) z :=
    decompose_ok ho hd (valid_residual hc hp hm) (remainder_scaled M)
  change ListSpec H (insertSixth M z.out) ∧
    ⟨M,z.out.den/6⟩ ∈ (insertSixth M z.out).cells ∧ 6*(z.out.den/6) = z.out.den
  have he := Nat.mul_div_cancel' hz.extends_den
  have hn := hz.den_pos
  have heq : (6:ℚ) * ↑(z.out.den/6) = z.out.den := by exact_mod_cast he
  refine ⟨⟨⟨hn,?_,?_⟩,?_,?_,?_,?_⟩, List.mem_cons_self, he⟩
  · intro c h
    rcases List.mem_cons.mp h with rfl|h
    · dsimp
      omega
    exact hz.positive _ h
  · change z.out.den/6 * 1 + total z.out.cells = z.out.den
    have ht : (total z.out.cells : ℚ) = z.out.den * (5/6:ℚ) := hz.total_mass
    have hq : (↑(z.out.den/6):ℚ)*1 + total z.out.cells = z.out.den := by linarith
    exact_mod_cast hq
  · intro c h
    rcases List.mem_cons.mp h with rfl|h
    · exact hm
    exact hz.perfect _ h
  · intro e
    have he' : (Coupling.score (used e) z.out.cells : ℚ) =
        z.out.den * ((2 - bit M e) / 6) := hz.marginal e
    change 3 * (z.out.den/6 * used e M + Coupling.score (used e) z.out.cells) = z.out.den
    have hq : (3:ℚ) * (↑(z.out.den/6) * (used e M : ℚ) +
        (Coupling.score (used e) z.out.cells : ℚ)) = z.out.den := by
      rw [he',used_eq,← heq]
      ring
    exact_mod_cast hq
  · exact Nat.succ_le_succ hz.length
  · exact hz.den_size.trans (Nat.add_le_add_right (by decide) _)

def factor (M : Finset E) := Mᶜ

variable {p : Law (Finset E)}

theorem complement_score (e : E) (xs : Rows (Finset E)) :
    Coupling.score (fun M => used e (factor M)) xs + Coupling.score (used e) xs =
    total xs := by
  induction xs with
  | nil => rfl
  | cons c l ih =>
    simp only [score_cons, total] at *
    by_cases h : e ∈ c.value <;> simp [used,factor,h] at * <;> omega

theorem ListSpec.factor_probability (hs : ListSpec H p) (e : E) :
    (p.map factor).prob (fun F => decide (e ∈ F)) true = 2/3 := by
  have h := complement_score e p.cells
  rw [hs.valid.mass] at h
  have ht := hs.third e
  have hq : 3*Coupling.score (fun M => used e (factor M)) p.cells = 2*p.den := by omega
  rw [Law.prob,Law.score_map]
  have hf : (fun M : Finset E => indicator (fun F : Finset E => decide (e ∈ F)) true (factor M)) =
      fun M => used e (factor M) := by ext M; simp [indicator,used]
  rw [hf]
  change (Coupling.score _ _ : ℚ) / p.den = _
  have hd : (p.den : ℚ) ≠ 0 := by exact_mod_cast hs.valid.den_pos.ne'
  rw [div_eq_div_iff hd (by norm_num)]
  rw [mul_comm]
  exact_mod_cast hq

theorem ListSpec.degree_two (hc : Cubic H) (hs : ListSpec H p)
    (z) (hz : z ∈ (p.map factor).cells) (C) (hC : H.star C) :
    hits z.value C = 2 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  change (C ∩ x.valueᶜ).card = 2
  have he := (hs.perfect x hx).star C hC
  unfold hits at he
  rw [← sdiff_eq_inter_compl]
  have ha := card_sdiff_add_card_inter C x.value
  rw [hc.degree _ hC,he] at ha
  omega


/-- A single vertex count controls both inputs to the tree bound.
This accommodates a distinguished matching and all extracted rows. -/
theorem ListSpec.leaf {n : ℕ} (hs : ListSpec H p) (he : Fintype.card E ≤ 2*n) :
    Valid (p.map factor) ∧ (p.map factor).cells.length ≤ 2*n+2 ∧
    (p.map factor).den < 2^(3 + (2*n)*(2*n+1)) := by
  refine ⟨hs.valid.map _,by rw [Law.length_map]; exact hs.rows.trans (by omega),?_⟩
  change p.den < _
  apply Nat.size_le.mp
  have hle : (Fintype.card E).size ≤ Fintype.card E := Nat.size_le.mpr Nat.lt_two_pow_self
  exact hs.bits.trans (Nat.add_le_add_left (Nat.mul_le_mul (hle.trans he)
    (Nat.succ_le_succ he)) _)

end Poly.Primitive
