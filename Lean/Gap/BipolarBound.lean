import Gap.BipolarOrder
import Gap.Extension

/-! # Averaging the two directions of a bipolar order

The only surcharge is one third per incidence beyond the first three.
The proof holds for arbitrary degrees and for every spanning subgraph
that remains two-connected.
-/
noncomputable section
namespace Gap.Bipolar
open Finset Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {s t : V}

def extra (G : SimpleGraph V) (v : V) : ℕ := (neigh G v).card - 3

def surplus (G : SimpleGraph V) : ℕ := ∑ v, extra G v

theorem prices {d p q : ℕ} (he : p + q = d) :
    charge d p + charge d q + (if p = 0 then 1 else 0) + (if q = 0 then 1 else 0)
      ≤ 4 + (d - 3) := by
  unfold charge
  split_ifs <;> omega

omit [DecidableEq V] in
theorem dual (G : SimpleGraph V) (f g : V → ℕ) (hf : Function.Injective f)
    (hr : ∀ i j, g i < g j ↔ f j < f i) (v : V) :
    out G f v + out G g v = (neigh G v).card := by
  have h : ((neigh G v).filter fun i => g i < g v) =
      ((neigh G v).filter fun i => ¬ f i < f v) := by
    ext i
    simp only [mem_filter,hr]
    exact and_congr_right fun hi => by
      have := hf.ne (mem_neigh.mp hi).ne
      omega
  unfold out
  rw [h,card_filter_add_card_filter_not]

theorem sink (G : SimpleGraph V) (f : V → ℕ)
    (hd : ∀ i, i ≠ t → ∃ j, G.Adj i j ∧ f j < f i) :
    out G f t = 0 := by
  obtain ⟨u,_,hu⟩ := exists_min_image univ f ⟨t,mem_univ _⟩
  have he : u = t := by
    by_contra h
    obtain ⟨j,_,hj⟩ := hd u h
    exact hj.not_ge (hu j (mem_univ _))
  subst u
  exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hi =>
    (mem_filter.mp hi).2.not_ge (hu i (mem_univ _)))

theorem bound (hn : 4 ≤ Fintype.card V) (hg : TwoConnected G) :
    ∃ m, Tour G m ∧ 3 * length m ≤ 4 * (Fintype.card V : ℝ) - 2 + surplus G := by
  obtain ⟨s,t,f,_,hf,hd,hu⟩ := exists_st hn hg
  obtain ⟨w,_,hw⟩ := exists_max_image univ f ⟨t,mem_univ _⟩
  let g (i : V) := f w - f i
  have hr (i j) : g i < g j ↔ f j < f i := by
    have := hw i (mem_univ _)
    have := hw j (mem_univ _)
    unfold g
    omega
  have hin : Function.Injective g := by
    intro i j he
    exact hf (le_antisymm (le_of_not_gt (mt (hr i j).mpr (not_lt_of_ge he.ge)))
      (le_of_not_gt (mt (hr j i).mpr (not_lt_of_ge he.le))))
  have hd' (i) (hi : i ≠ s) : ∃ j, G.Adj i j ∧ g j < g i := by
    obtain ⟨j,ha,hj⟩ := hu i hi
    exact ⟨j,ha,(hr _ _).mpr hj⟩
  obtain ⟨x,hx,hxf⟩ := priced hn hg f hf hd
  obtain ⟨y,hy,hyg⟩ := priced hn hg g hin hd'
  have loc (v : V) : (charge (neigh G v).card (out G f v) : ℝ) +
      charge (neigh G v).card (out G g v) + (if v = t then 1 else 0) +
      (if v = s then 1 else 0) ≤ 4 + extra G v := by
    have h := prices (dual G f g hf hr v)
    have ht : v = t → out G f v = 0 := by rintro rfl;exact sink G f hd
    have hs : v = s → out G g v = 0 := by rintro rfl;exact sink G g hd'
    unfold extra
    norm_cast
    split_ifs at * <;> grind
  have hl := sum_le_sum (s := univ) fun v _ => loc v
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    nsmul_eq_mul] at hl
  simp only [surplus,Nat.cast_sum]
  rcases le_total (length x) (length y) with h|h
  · exact ⟨x,hx,by linarith⟩
  · exact ⟨y,hy,by linarith⟩

theorem spanning (hn : 4 ≤ Fintype.card V) (hg : TwoConnected H) (hle : H ≤ G)
    (hs : (surplus H : ℝ) ≤ 4 * (LP G - Fintype.card V) + 2) :
    ∃ m, Tour G m ∧ 3 * length m ≤ 4 * LP G := by
  obtain ⟨m,hm,hcost⟩ := bound hn hg
  exact ⟨m,hm.mono hle,by linarith⟩

end Gap.Bipolar
