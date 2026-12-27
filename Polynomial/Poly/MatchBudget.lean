import Poly.MatchTurns

/-! # A concrete bit budget for a residual and its emitted prefix -/
namespace Poly.Matching.Batch
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime
open GraphicTSP.Search Cslib.Complexity

variable {G : MGraph} {D l d : ℕ}

theorem rational_length {q : ℚ} (h : Grid D q) (hD : 0 < D)
    (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (hD' : D.size ≤ l) :
    (encRat q).length ≤ 3*l+3 := by
  have hnum₀ : (0:ℚ) ≤ q.num := by rw [← Rat.mul_den_eq_num]; positivity
  have hnum₁ : (q.num:ℚ) ≤ q.den := by
    rw [← Rat.mul_den_eq_num]
    exact mul_le_of_le_one_left (by positivity) h₁
  have hn : q.num.natAbs ≤ q.den := by
    have hp : 0 ≤ q.num := by exact_mod_cast hnum₀
    have hh : q.num ≤ (q.den:ℤ) := by exact_mod_cast hnum₁
    exact_mod_cast (show (q.num.natAbs:ℤ) ≤ q.den by rw [Int.natCast_natAbs,abs_of_nonneg hp];exact hh)
  rw [length_encRat]
  have hsize := (Nat.size_le_size (h.den_le hD)).trans hD'
  have := Nat.size_le_size hn
  omega

theorem values_length {x : Point G.Edge} {H : System G.Edge} (hx : Feasible H x)
    (hm : x.mass ≤ 1) (hs : Scaled D x) (hl : D.size ≤ l) :
    (valuesCode (values x)).length ≤ 2*(G.edges.length*(2*(3*l+3)+1))+1+(3*l+3) := by
  have he (q : ℚ) (h : q ∈ (values x).1) : (encRat q).length ≤ 3*l+3 := by
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp h
    exact rational_length (hs.edge e) hs.pos (hx.pos e) ((hx.le_mass e).trans hm) hl
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (length_encList_le'
    _ _ he (values_size x).le)) _) (rational_length hs.mass hs.pos hx.mass hm hl)

def Short (l d : ℕ) (xs : List TrialData) :=
  ∀ u ∈ xs, (trialCode u).length ≤ 2*(d*3)+1+(3*l+3)

theorem short_snoc {xs : List TrialData} (hs : Short l G.edges.length xs)
    {M : Finset G.Edge} {q : ℚ} (hl : (encRat q).length ≤ 3*l+3) :
    Short l G.edges.length (xs ++ [(mask G M,q)]) := by
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · exact hs u h
  obtain rfl := List.mem_singleton.mp h
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (length_encList_bool_le _ (by simp [mask]))) _) hl

theorem tape_length {x : Point G.Edge} {H : System G.Edge} (hx : Feasible H x)
    (hm : x.mass ≤ 1) (hs : Scaled D x) (hl : D.size ≤ l)
    {xs : List TrialData} (hxs : Short l G.edges.length xs) (hn : xs.length ≤ G.edges.length+1) :
    (tapeCode ((values x,D),xs)).length ≤ bitsNeeded G.edges.length l := by
  rw [length_encPair,length_encPair]
  have hnat : (encNat D).length = D.size := by simp [encNat_apply,Nat.size_eq_bits_len]
  dsimp only
  rw [hnat]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (values_length hx hm hs hl)) _)
      hl)) _) (length_encList_le' _ _ hxs hn)

end Poly.Matching.Batch
