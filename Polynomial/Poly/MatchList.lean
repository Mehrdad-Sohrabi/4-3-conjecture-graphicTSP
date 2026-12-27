import Poly.MatchExtract
import Poly.CoupleLaw

/-! # A bounded list with integer masses

The denominator is accumulated on descent. On return every emission is
written with that same final denominator, ready for boundary coupling.
-/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
open Coupling (Law Valid Positive total)
variable [Fintype E] {H : System E} {O : Oracle E} {x : Point E} {D n : ℕ}

def units (D : ℕ) (t : ℚ) : ℕ := ((D:ℚ) * t).num.toNat

theorem units_eq {t : ℚ} (hd : 0 < D) (ht : 0 < t) (hs : Grid D t) :
    (units D t : ℚ) = (D:ℚ)*t := by
  obtain ⟨z,hz⟩ := hs
  have hz' : (0:ℚ) < z := hz ▸ (show 0 < (D:ℚ)*t by positivity)
  have hz'' : 0 ≤ z := by exact_mod_cast hz'.le
  rw [units,hz,Rat.num_intCast,← Int.cast_natCast,Int.toNat_of_nonneg hz'']

def used (e : E) (M : Finset E) : ℕ := if e ∈ M then 1 else 0

omit [Fintype E] in
theorem used_eq (e : E) (M : Finset E) : (used e M : ℚ) = bit M e := by
  simp [used,bit]

abbrev Result (E : Type) := Run (Law (Finset E))

def empty (E : Type) (D : ℕ) : Result E := ⟨⟨D,[]⟩,0,0⟩

def emit (a : Run (Extraction E)) (z : Result E) : Result E :=
  ⟨⟨z.out.den,⟨a.out.edges,units z.out.den a.out.t⟩::z.out.cells⟩,
    a.weighted + z.weighted,a.separated + z.separated⟩

def loop (O : Oracle E) (x : Point E) (D : ℕ) : ℕ → Result E
  | 0 => empty E D
  | n+1 =>
    if x.mass = 0 then empty E D else
      let a := extract O x D
      emit a (loop O (residual x a.out) (D*a.out.q) n)

def decompose (O : Oracle E) (x : Point E) (D : ℕ) : Result E :=
  loop O x D (Fintype.card E + 1)

structure Decomposes (H : System E) (x : Point E) (D n : ℕ) (z : Result E) : Prop where
  den_pos : 0 < z.out.den
  extends_den : D ∣ z.out.den
  den_bound : z.out.den ≤ D * (Fintype.card E)^n
  positive : Positive z.out.cells
  perfect : ∀ p ∈ z.out.cells, Perfect H p.value
  total_mass : (total z.out.cells : ℚ) = z.out.den * x.mass
  marginal : ∀ e, (Coupling.score (used e) z.out.cells : ℚ) = z.out.den * x.r e
  length : z.out.cells.length ≤ n
  weighted : z.weighted ≤ n * (Fintype.card E + 1)
  separated : z.separated ≤ n * (2 * Fintype.card E + 1)

theorem Decomposes.valid {z : Result E} (hz : Decomposes H x D n z) (hp : x.mass = 1) :
    Valid z.out := by
  refine ⟨hz.den_pos,hz.positive,?_⟩
  have h := hz.total_mass
  rw [hp,mul_one] at h
  exact_mod_cast h

theorem empty_ok (hd : 1 ≤ Fintype.card E) (hx : Feasible H x) (hs : Scaled D x)
    (h : x.mass = 0) (n : ℕ) : Decomposes H x D n (empty E D) := by
  have he (e : E) : x.r e = 0 := le_antisymm (h ▸ hx.le_mass e) (hx.pos e)
  refine ⟨hs.pos,dvd_refl _,?_,by simp [empty,Positive],by simp [empty],by simp [empty,h],
    by simp [empty,he],Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  exact Nat.le_mul_of_pos_right _ (pow_pos hd _)

theorem emit_ok {a : Run (Extraction E)} {z : Result E} (ha : Extracted H x D a)
    (hz : Decomposes H (residual x a.out) (D*a.out.q) n z) :
    Decomposes H x D (n+1) (emit a z) := by
  have hu := units_eq hz.den_pos ha.pos (ha.grid.factor hz.extends_den)
  have hpos : 0 < units z.out.den a.out.t := by
    have hd := hz.den_pos
    have ht := ha.pos
    exact_mod_cast (show (0:ℚ) < units z.out.den a.out.t by rw [hu]; positivity)
  refine ⟨hz.den_pos,dvd_trans (dvd_mul_right _ _) hz.extends_den,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine hz.den_bound.trans ?_
    rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha.qle)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hh
    · exact hpos
    exact hz.positive _ hh
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hh
    · exact ha.perfect
    exact hz.perfect _ hh
  · simp only [emit,Coupling.total_cons,Nat.cast_add,hu,hz.total_mass,residual,Point.sub]
    ring
  · intro e
    simp only [emit,Coupling.score_cons,Nat.cast_add,Nat.cast_mul,hu,used_eq,hz.marginal,
      residual,Point.sub]
    ring
  · exact Nat.succ_le_succ hz.length
  · rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add ha.weighted hz.weighted
  rw [Nat.succ_mul,add_comm]
  exact Nat.add_le_add ha.separated hz.separated

theorem loop_ok (ho : Correct H O) (hd : 1 ≤ Fintype.card E)
    (hx : Feasible H x) (hs : Scaled D x) (n : ℕ)
    (hn : 0 < x.mass → dim x (Tight H x) < n) :
    Decomposes H x D n (loop O x D n) := by
  induction n generalizing x D with
  | zero =>
    have hz : x.mass = 0 := by
      by_contra h
      exact Nat.not_lt_zero _ (hn (lt_of_le_of_ne hx.mass (Ne.symm h)))
    exact empty_ok hd hx hs hz 0
  | succ n ih =>
    rw [loop]
    split
    · exact empty_ok hd hx hs (by assumption) _
    next h =>
      have hp := lt_of_le_of_ne hx.mass (Ne.symm h)
      have ha := extract_ok ho hd hx hs hp
      exact emit_ok ha (ih ha.feasible ha.scaled
        (fun h' => lt_of_lt_of_le (ha.descent h') (Nat.le_of_lt_succ (hn hp))))

theorem decompose_ok (ho : Correct H O) (hd : 1 ≤ Fintype.card E)
    (hx : Feasible H x) (hs : Scaled D x) :
    Decomposes H x D (Fintype.card E+1) (decompose O x D) :=
  loop_ok ho hd hx hs _ (fun _ => Nat.lt_succ_of_le (dim_le _ _))

end Poly.Matching
