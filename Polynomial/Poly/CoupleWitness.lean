import Poly.CoupleScan

/-! # Two-state and three-state witness guarantees, Section 5 -/
namespace Poly.Coupling
variable {α : Type} {p : Law α} {n : ℕ}

/-- Scan twice. Select the two actual witnesses, in order of the virtual bit. -/
def dummy (p : Law α) (state : α → Bool) (cost : α → ℕ) : Option (α × α) := do
  let a ← (scan state cost false p.cells).1
  let b ← (scan state cost true p.cells).1
  return (a,b)

/-- Scan three times, indexed by the omitted spoke. -/
def hub (p : Law α) (state : α → Fin 3) (cost : α → ℕ) : Option (α × α × α) := do
  let a ← (scan state cost 0 p.cells).1
  let b ← (scan state cost 1 p.cells).1
  let c ← (scan state cost 2 p.cells).1
  return (a,b,c)

theorem dummy_bound {state : α → Bool} {cost : α → ℕ} (hp : Valid p)
    (h : p.prob state true = 2/3)
    (hm : 3 * p.mean (fun x => (cost x : ℚ)) ≤ 4 * n - 6) :
    ∃ a b, dummy p state cost = some (a,b) ∧
      Best state cost false p.cells a ∧ Best state cost true p.cells b ∧
      cost a + 2 * cost b + 6 ≤ 4 * n := by
  have h₀ := hp.false_prob state
  rw [h] at h₀
  obtain ⟨a,ha,hta⟩ := scan_exists cost (show 0 < p.prob state false by rw [h₀];norm_num)
  obtain ⟨b,hb,htb⟩ := scan_exists cost (show 0 < p.prob state true by rw [h];norm_num)
  refine ⟨a,b,by simp [dummy,ha,hb],hta,htb,?_⟩
  have hf := fee_mean p state cost
  rw [Fintype.sum_bool] at hf
  simp only [fee,ha,hb,Option.map_some,Option.getD_some,h,h₀] at hf
  exact_mod_cast (show (cost a : ℚ) + 2 * cost b + 6 ≤ 4 * n by linarith)

theorem hub_bound {state : α → Fin 3} {cost : α → ℕ} (hp : Valid p)
    (h : ∀ i, p.prob (spoke state i) true = 2/3)
    (hm : 3 * p.mean (fun x => (cost x : ℚ)) ≤ 4 * n - 6) :
    ∃ a b c, hub p state cost = some (a,b,c) ∧
      Best state cost 0 p.cells a ∧ Best state cost 1 p.cells b ∧
      Best state cost 2 p.cells c ∧ cost a + cost b + cost c + 6 ≤ 4 * n := by
  have hu (i) := omitted_prob hp state (h i)
  have hs (i) := scan_exists cost (show 0 < p.prob state i by rw [hu]; norm_num)
  obtain ⟨a,ha,hta⟩ := hs 0
  obtain ⟨b,hb,htb⟩ := hs 1
  obtain ⟨c,hc,htc⟩ := hs 2
  refine ⟨a,b,c,by simp [hub,ha,hb,hc],hta,htb,htc,?_⟩
  have hf := fee_mean p state cost
  rw [Fin.sum_univ_three] at hf
  simp only [fee,ha,hb,hc,Option.map_some,Option.getD_some,hu] at hf
  exact_mod_cast (show (cost a : ℚ) + cost b + cost c + 6 ≤ 4 * n by linarith)

end Poly.Coupling
