import Poly.Dispatch

/-! # Compile one affine pricing problem into a binary walk program
A pointwise bound on the cost of the realization is enough. In
particular this does not require the join to have any specified
single-edge marginals. The LP value occurs solely in the analysis.
-/
namespace Poly
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime Poly.Affine
variable {n : ℕ}

abbrev Plan := GraphInput → PriceInput
abbrev Restore := GraphInput × List Bool → Menu

def menuOf (make : Plan) (lift : Restore) (g : GraphInput) : Menu :=
  lift (g,chooseEven (make g))

theorem menuOf_time {make : Plan} {lift : Restore}
    (hm : ComputableInPolyTime make encGraphInput encPrice)
    (hr : ComputableInPolyTime lift (encPair encGraphInput encBoolList) encMenu) :
    ComputableInPolyTime (menuOf make lift) encGraphInput encMenu :=
  hr.comp (id'.prod (chooseEven_time.comp hm))

/-- Two numerical checks. The first evaluates the envelope at 2/3,
the second checks the actual cost of implementing each permissible bit set. -/
def Priced (G : SimpleGraph (Fin n)) (make : Plan) (lift : Restore) : Prop :=
  ∃ (H : MGraph) (D : List ℕ) (w : H.Edge → ℚ) (a : ℚ),
    make (graphInput G) = (H,D,List.ofFn w) ∧ H.WF ∧ H.NoBridge ∧
    (∀ v ∈ D, H.deg v = 3) ∧
    3 * (a:ℝ) + 2 * (H.wsum w (fun _ => true) : ℝ) ≤ 4 * (Gap.LP G - 1) ∧
    ∀ b : List Bool, H.EvenOn D (H.bits b) →
      ∃ l, Available G (lift (graphInput G,b)) l ∧
        (l.sum : ℚ) ≤ a + H.wsum w (H.bits b)

theorem priced_bound {G : SimpleGraph (Fin n)} (hn : 4 ≤ n) (hg : G.Connected)
    {make : Plan} {lift : Restore} (hp : Priced G make lift) :
    3 * ((finish (graphInput G,menuOf make lift (graphInput G))).length : ℝ) ≤
      4 * (Gap.LP G - 1) := by
  obtain ⟨H,D,w,a,he,hw,hb,hd,hprice,hex⟩ := hp
  unfold menuOf
  rw [he]
  let b := chooseEven (H,D,List.ofFn w)
  obtain ⟨hvalid,hbound⟩ := chooseEven_spec hw hb w hd
  obtain ⟨l,⟨hm,ht⟩,hl⟩ := hex b hvalid
  have hmin := (finish_spec (by omega) hg (lift (graphInput G,b))).2.2 l hm ht
  have hcost : 3 * (l.sum : ℚ) ≤ 3 * a + 2 * H.wsum w (fun _ => true) := by
    change 3 * H.wsum w (H.bits b) ≤ _ at hbound
    linarith
  have hr : 3 * (l.sum : ℝ) ≤ 3 * (a:ℝ) + 2 * (H.wsum w (fun _ => true) : ℝ) := by
    exact_mod_cast hcost
  refine le_trans ?_ (hr.trans hprice)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmin) (by norm_num)

theorem by_affine {make : Plan} {lift : Restore}
    (hm : ComputableInPolyTime make encGraphInput encPrice)
    (hr : ComputableInPolyTime lift (encPair encGraphInput encBoolList) encMenu)
    (h : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), 4 ≤ m → H.Connected →
      2 * Gap.LP H + 1 < 3 * (m:ℝ) → Priced H make lift) :
    Solves (fromMenu (menuOf make lift)) :=
  by_bound (menuOf_time hm hr)
    (fun H hn hg hl => priced_bound hn hg (h H hn hg hl))

end Poly
