import Poly.LoansDefs
import Poly.LoansDirect

/-! # Equivalence of the binary discount test and the local expected cost -/
namespace Poly.Layout.Physical.Loans
open GraphicTSP GraphicTSP.Input GraphicTSP.Search Finset Gap Gap.Ear Gap.Contraction
open Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim Gap.Ear.Wiring
open Poly.Weave Poly.Weave.Hybrid Poly.Kernel
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {v : Fin n} {l : Coupling.Law (List Bool)}

theorem selected {A : Rows} {p : Common} {o : Weave.Offer}
    (ht : o.2.any (valid ((A,p),o.1))) :
    best (A,p) o ∈ o.2 ∧ valid ((A,p),o.1) (best (A,p) o) := by
  obtain ⟨t,hm,hv⟩ := List.any_eq_true.mp ht
  have hx : t ∈ o.2.filter (valid ((A,p),o.1)) := List.mem_filter.mpr ⟨hm,hv⟩
  obtain ⟨y,hy⟩ := exists_argminBy (key:=Weave.score A.length) (List.ne_nil_of_mem hx)
  unfold best
  rw [hy]
  exact List.mem_filter.mp (argminBy_mem hy)

theorem arithmetic (l : Coupling.Law (List Bool)) (f : List Bool → ℕ) (m : ℕ)
    (hd : 0 < l.den) :
    3 * Coupling.score f l.cells + 2 * l.den ≤ 8 * m * l.den ↔
      ∑ i, weight l i * (3 * ((f (state l i) : ℝ) / 2)) ≤ 4 * (m : ℝ) - 1 := by
  have he : (∑ i, weight l i * (3 * ((f (state l i) : ℝ) / 2))) =
      3 * ((Coupling.score f l.cells : ℝ) / l.den) / 2 := by
    rw [← real_score, mul_sum,Finset.sum_div]
    exact sum_congr rfl fun i _ => by unfold state; ring
  rw [he, ←Nat.cast_le (α:=ℝ)]
  push_cast
  have hd' : (0 : ℝ) < l.den := by exact_mod_cast hd
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ hd']
  constructor <;> intro h <;> linarith

noncomputable def ask (d : Record) (C : Cover G) (w : Solution) (v : Fin n)
    (l : Coupling.Law (List Bool)) (k : C.Piece) : Question :=
  (((((graphInput G,d),v.val),w),l),name d C k)

set_option maxHeartbeats 400000 in
theorem exact_test (h : Recorded d C) (hw : Written d C X w) (hd : 0 < l.den) :
    cheap (ask d C w v l k) ↔
    Earns G (fiber k) v X.level (fun i => shared ((graphInput G,d),v.val) w (state l i))
      (weight l) (station (graphInput G,d) w (name d C k)) (base k - 1) := by
  let q := ask d C w v l k
  let p := fun i => shared ((graphInput G,d),v.val) w (state l i)
  let u := station (graphInput G,d) w (name d C k)
  let o := fun i => offer n (p i) u
  let t := fun i => best (hostRows (graphInput G),p i) (o i)
  obtain ⟨hs,hf⟩ := vertex_spec h k
  have hv (i) : Weave.Fits G v X.level (p i) (fiber k) (o i).1 := by
    refine ⟨hs,hf,rfl,ranks_eq h hw,?_⟩
    intro a ha b hb
    unfold Wiring.level
    rw [mem_fiber.mp ha,mem_fiber.mp hb]
  have he (i) : menu q (state l i) = o i := by
    change offer (order d) (p i) u = _
    rw [order_eq h]
  have hsize : size q = (fiber k).card := hs.card.symm.trans (congrArg Finset.card hf)
  have ht (i) : amount q (state l i) = Weave.score n (t i) := by
    rw [amount,he]
    change Weave.score (order d) (t i) = _
    rw [order_eq h]
  have hx : (l.cells.all fun z => usable q z.value) ↔
      ∀ i, (o i).2.any (valid ((hostRows (graphInput G),p i),(o i).1)) := by
    rw [List.all_eq_true]
    constructor
    · intro H i
      have hh : usable q (state l i) := H _ (l.cells.get_mem i)
      rw [usable,he] at hh
      exact hh
    intro H z hz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    change usable q (state l i) = true
    rw [usable,he]
    exact H i
  change cheap q ↔ _
  rw [cheap,Bool.and_eq_true,decide_eq_true_eq]
  change (l.cells.all fun z => usable q z.value) = true ∧
    3 * Coupling.score (amount q) l.cells + 2 * l.den ≤ 8 * size q * l.den ↔ _
  rw [hx,arithmetic l _ _ hd,hsize]
  simp only [ht,← Weave.cost]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨fun i => 3 * Gap.length (Block.tourMatrix n (t i)),?_,hb⟩
    intro i
    obtain ⟨hm,hv'⟩ := selected (ha i)
    exact ⟨t i,hm,(valid_iff (hostRows_codes G) (hv i)).mp hv',le_rfl⟩
  rintro ⟨f,hh,hf⟩
  constructor
  · intro i
    obtain ⟨t,hm,hv',_⟩ := hh i
    exact List.any_eq_true.mpr ⟨t,hm,(valid_iff (hostRows_codes G) (hv i)).mpr hv'⟩
  refine le_trans ?_ hf
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (best_of (hostRows_codes G) (hv i) (hh i)).2 (by unfold weight; positivity)

end Poly.Layout.Physical.Loans
