import Gap.Reduction

/-!
# The supremum over all connected graphs on at least two vertices

An arbitrary lower cutoff on the order gives the same supremum.
The lower bound uses exact theta graph values. The saving in the
rounding theorem rules out attainment at every finite order.
-/
noncomputable section
namespace Gap
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem Theta.optima (n : ℕ) : LP (graph n) = 3 * ((n : ℝ) + 2) ∧
    tsp (graph n) = 4 * ((n : ℝ) + 2) - 2 := by
  obtain ⟨x,hx,he⟩ := LP_attained ⟨_,unit_feasible n⟩
  obtain ⟨t,ht,he'⟩ := tsp_attained ⟨_,witness_tour n⟩
  exact ⟨le_antisymm ((unit_feasible n).LP_le.trans_eq (cost_unit n)) ((cost_ge hx).trans_eq he),
    le_antisymm ((witness_tour n).tsp_le.trans_eq (length_witness n)) ((length_ge ht).trans_eq he')⟩

/-- Arbitrarily large instances approach the supremum from below. -/
theorem Theta.approach (m : ℕ) {r : ℝ} (hr : r < 4 / 3) :
    ∃ n : ℕ, m ≤ Fintype.card (Theta.V n) ∧
      r < tsp (graph n) / LP (graph n) ∧ tsp (graph n) / LP (graph n) < 4 / 3 := by
  have hd : 0 < 4 - 3 * r := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (4 - 3 * r))
  let k := n + m
  have hlarge := (div_lt_iff₀ hd).mp hn
  have hle : (n : ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
  obtain ⟨h₁,h₂⟩ := optima k
  refine ⟨k,by simp [Theta.V,k]; omega,?_⟩
  rw [h₁,h₂,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hle hd.le]
  linarith

/-- This inequality includes orders two and three, where the stronger floor
estimate for order at least four need not hold. -/
theorem strict_ratio_of_rounding (hr : CoverRounding) (hn : 2 ≤ Fintype.card V)
    (hg : G.Connected) : tsp G / LP G < 4 / 3 := by
  have hf := (feasible_iff_connected hn).mpr hg
  obtain ⟨x,hx,he⟩ := LP_attained hf
  have h {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {y : W → W → ℝ}
      (hw : 4 ≤ Fintype.card W) (_ : TwoConnected H) (hy : Feasible H y) (_ : True) :
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y - 2 := by
    obtain ⟨t,ht,hc⟩ := of_blockBound (block_of_rounding hr) hw hy
    exact ⟨t,ht,by linarith⟩
  obtain ⟨t,ht,hc,_⟩ := Blocks.all_orders (fun _ => True) (fun _ _ => trivial) h _ rfl hn hx trivial
  apply (div_lt_iff₀ (LP_pos hn hf)).mpr
  linarith [ht.tsp_le]

/-- A lower order cutoff of two gives every connected instance with positive LP value. -/
def connectedRatiosFrom (m : ℕ) : Set ℝ :=
  {r | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
    m ≤ Fintype.card W ∧ H.Connected ∧ tsp H / LP H = r}

theorem ratio_from_of_rounding (hr : CoverRounding) {m : ℕ} (hm : 2 ≤ m) :
    sSup (connectedRatiosFrom m) = 4 / 3 ∧ (4 / 3 : ℝ) ∉ connectedRatiosFrom m := by
  have hup : ∀ r ∈ connectedRatiosFrom m, r < 4 / 3 := by
    rintro _ ⟨W,_,_,H,hn,hg,rfl⟩
    exact strict_ratio_of_rounding hr (hm.trans hn) hg
  have hb : BddAbove (connectedRatiosFrom m) := ⟨4 / 3,fun r h => (hup r h).le⟩
  have hl : ∀ r : ℝ, r < 4 / 3 → ∃ t ∈ connectedRatiosFrom m, r < t := by
    intro r hr
    obtain ⟨n,hn,h,_⟩ := Theta.approach m hr
    exact ⟨_,⟨_,_,_,_,hn,(Theta.unit_feasible n).connected (by omega),rfl⟩,h⟩
  obtain ⟨t,ht,_⟩ := hl 0 (by norm_num)
  refine ⟨le_antisymm (csSup_le ⟨_,ht⟩ fun r h => (hup r h).le) ?_,
    fun h => lt_irrefl _ (hup _ h)⟩
  by_contra! hs
  obtain ⟨r,hr,hlt⟩ := hl _ hs
  exact hlt.not_ge (le_csSup hb hr)

end Gap
