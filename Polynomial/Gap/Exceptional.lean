import Gap.Ring
import Gap.Initial

/-!
# Section 4: the exceptional upward alternation

A high corner w with unit neighbors u and v cannot be on a different
ring from the low half-edge uv. Otherwise round upward at both w and u
and delete wu. This preserves every degree and every low triangle, and
strictly reduces the positive support of the chosen optimum.
-/

noncomputable section
namespace Gap

open Finset Slots Gap.Ring
open scoped Classical

variable {V : Type} [Fintype V] {x z : V → V → ℝ} {w u v : V}

namespace Upward

/-- A simultaneous upward change on the two rings, before deleting wu. -/
structure Raise (z : V → V → ℝ) (w u : V) (d : V → V → ℝ) : Prop where
  symm : ∀ i j, d i j = d j i
  supp : ∀ i j, ¬ (halves z).Adj i j → d i j = 0
  changes : ∀ i j, d i j ≠ 0 → d i j = 1/2 ∨ d i j = -(1/2)
  row : ∀ i, deg d i = (if i = w then 1 else 0) + (if i = u then 1 else 0)

theorem exists_raise (hz : HalfOptimal x z) (hn : Unsplit z)
    (hc : (neigh (halves z) w).Nonempty) (huv : (halves z).Adj u v)
    (hdis : ¬ (halves z).Reachable w u) :
    ∃ d, Raise z w u d := by
  have hr := hz.rings_rigid hn
  have hu : (neigh (halves z) u).Nonempty := ⟨v,mem_neigh.mpr huv⟩
  obtain ⟨p,hp⟩ := exists_elimination (hz.cycles hn) hr hc
  obtain ⟨q,hq⟩ := exists_elimination (hz.cycles hn) hr hu
  let d := fun i j => -(p i j) - q i j
  refine ⟨d,?_,?_,?_,?_⟩
  · intro i j
    simp only [d,hp.symm i j,hq.symm i j]
  · intro i j h
    simp [d,hp.supp i j h,hq.supp i j h]
  · intro i j h
    have hsep : p i j = 0 ∨ q i j = 0 := by
      by_contra! h'
      exact hdis (((hp.support_iff hr i j).mp h'.1).2.trans
        ((hq.support_iff hr i j).mp h'.2).2.symm)
    unfold d at h ⊢
    rcases hsep with hi|hj
    · rw [hi, neg_zero, zero_sub] at h ⊢
      rcases (hq.entries i j).resolve_left (neg_ne_zero.mp h) with hj|hj <;> norm_num [hj]
    · rw [hj, sub_zero] at h ⊢
      rcases (hp.entries i j).resolve_left (neg_ne_zero.mp h) with hi|hi <;> norm_num [hi]
  · intro i
    have hp' : deg p i = if i = w then -1 else 0 := by
      split
      · next h => rw [h,hp.root]
      · next h => exact hp.others i h
    have hq' : deg q i = if i = u then -1 else 0 := by
      split
      · next h => rw [h,hq.root]
      · next h => exact hq.others i h
    have he : deg d i = -(deg p i) - deg q i := by
      simp [d,deg,sum_sub_distrib,sum_neg_distrib]
    rw [he,hp',hq']
    split_ifs <;> ring

variable {d : V → V → ℝ}

lemma Raise.half (h : Raise z w u d) {i j : V} (hij : d i j ≠ 0) :
    (halves z).Adj i j := by_contra fun h' => hij (h.supp i j h')

lemma Raise.box (h : Raise z w u d) (hz : HalfOptimal x z) (i j : V) :
    0 ≤ z i j + d i j ∧ z i j + d i j ≤ 1 := by
  by_cases hd : d i j = 0
  · rw [hd, add_zero]
    exact ⟨hz.nonneg i j,hz.capped i j⟩
  rw [hz.half_adj.mp (h.half hd)]
  rcases h.changes i j hd with h'|h' <;> norm_num [h']

lemma Raise.fixed (h : Raise z w u d) {i j : V} (hij : z i j ≠ 1/2) :
    d i j = 0 := h.supp i j (fun g => hij g.2.1)

/-- Two distinct half neighbors exhaust the fractional row. -/
lemma pair (hn : Unsplit z) {i j k : V}
    (hij : (halves z).Adj i j) (hik : (halves z).Adj i k)
    (hjk : j ≠ k) : fracRow z i = {j,k} := by
  have hm {b : V} (hb : (halves z).Adj i b) : b ∈ fracRow z i :=
    mem_fracRow.mpr (by rw [hb.2.1]; norm_num [Frac])
  symm
  apply eq_of_subset_of_card_le (insert_subset (hm hij) (singleton_subset_iff.mpr (hm hik)))
  rw [card_pair hjk]
  exact hn i

/-- The third edge across the two low neighbors of u cannot be unit:
one end is v, already incident with a unit edge to w. -/
lemma chord (hz : HalfOptimal x z) (hn : Unsplit z)
    (hw : 3 ≤ deg x w) (hu : deg x u < 3) (hv : deg x v < 3)
    (hwv : z w v = 1) (huv : (halves z).Adj u v)
    {j k : V} (hj : deg x j < 3) (hk : deg x k < 3)
    (huj : (halves z).Adj u j) (huk : (halves z).Adj u k)
    (hjk : j ≠ k) : z j k ≠ 1 := by
  have hvd := hz.low_degree huv.ne.symm hv hu (hz.frac_adj.mp huv.symm).1
  have hvf := mem_fracRow.mpr (hz.frac_adj.mp huv)
  rw [pair hn huj huk hjk,mem_insert,mem_singleton] at hvf
  have no_unit (r : V) (hr : deg x r < 3) (hru : r ≠ u) : z v r ≠ 1 := by
    intro h
    have hwu : w ≠ u := by intro he; rw [he] at hw; linarith
    have hwr : w ≠ r := by intro he; rw [he] at hw; linarith
    have hsum : (∑ i ∈ ({w,u,r} : Finset V), z v i) ≤ deg z v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hz.nonneg v i
    rw [sum_insert (by simp [hwu,hwr]),sum_insert (by simpa using hru.symm),sum_singleton,
      hz.symm v w,hwv,h,hz.half_adj.mp huv.symm] at hsum
    linarith
  rcases hvf with rfl|rfl
  · exact no_unit _ hk huk.ne.symm
  · rw [hz.symm]
    exact no_unit _ hj huj.ne.symm

/-- On a low triangle, an increased edge with a second surviving half-edge
must meet it at u. The opposite edge cannot be an old unit. -/
lemma Raise.fork (h : Raise z w u d) (hz : HalfOptimal x z) (hn : Unsplit z)
    (hw : 3 ≤ deg x w) (hu : deg x u < 3) (hv : deg x v < 3)
    (hwv : z w v = 1) (huv : (halves z).Adj u v)
    {i j k : V} (hi : deg x i < 3) (hj : deg x j < 3) (hk : deg x k < 3)
    (hjk : j ≠ k) (hij : 0 < d i j) (hik : z i k = 1/2)
    (hpos : 0 < z i k + d i k) : i = u ∧ z j k ≠ 1 := by
  have ha := h.half hij.ne'
  have hb := hz.half_adj.mpr hik
  have hiw : i ≠ w := by intro he; rw [he] at hi; linarith
  have hiu : i = u := by
    by_contra hne
    have hdeg := h.row i
    have hrow : deg d i = ∑ b ∈ fracRow z i, d i b := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro b _ hb'
      exact h.supp i b (fun g => hb' (mem_fracRow.mpr (hz.frac_adj.mp g)))
    rw [hrow,pair hn ha hb hjk,sum_insert (by simpa using hjk),sum_singleton,
      ite_eq_right hiw,ite_eq_right hne] at hdeg
    rcases h.changes i j hij.ne' with hg|hg <;> linarith
  exact ⟨hiu,by subst i; exact chord hz hn hw hu hv hwv huv hj hk ha hb hjk⟩

lemma Raise.tri (h : Raise z w u d) (hz : HalfOptimal x z) (hn : Unsplit z)
    (hw : 3 ≤ deg x w) (hu : deg x u < 3) (hv : deg x v < 3)
    (hwv : z w v = 1) (huv : (halves z).Adj u v)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : deg x i < 3) (hj : deg x j < 3) (hk : deg x k < 3) :
    (z i j + d i j) + (z j k + d j k) + (z k i + d k i) ≤ 2 := by
  have old := hz.tri i j k hij hik hjk hi hj hk
  have no_raise (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (ha : deg x a < 3) (hb : deg x b < 3) (hc : deg x c < 3)
      (hbc : 0 < z b c + d b c) (hca : 0 < z c a + d c a) :
      d a b ≤ 0 := by
    by_contra! inc
    have hab := hz.half_adj.mp (h.half inc.ne')
    have inc' : 0 < d b a := by rwa [h.symm]
    rw [hz.symm c a,h.symm c a] at hca
    have hz₁ : z a c ≠ 0 := by
      intro h0
      rw [h.fixed (show z a c ≠ 1/2 by linarith),h0] at hca
      norm_num at hca
    have hz₂ : z b c ≠ 0 := by
      intro h0
      rw [h.fixed (show z b c ≠ 1/2 by linarith),h0] at hbc
      norm_num at hbc
    have f₁ := h.fork hz hn hw hu hv hwv huv ha hb hc bc inc
    have f₂ := h.fork hz hn hw hu hv hwv huv hb ha hc ac inc'
    rcases (hz.entries a c).resolve_left hz₁ with ha'|ha' <;>
      rcases (hz.entries b c).resolve_left hz₂ with hb'|hb'
    · exact ab ((f₁ ha' hca).1.trans (f₂ hb' hbc).1.symm)
    · exact (f₁ ha' hca).2 hb'
    · exact (f₂ hb' hbc).2 ha'
    · have horig := hz.tri a b c ab ac bc ha hb hc
      rw [hz.symm c a] at horig
      linarith
  by_contra! hbad
  have b₁ := (h.box hz i j).2
  have b₂ := (h.box hz j k).2
  have b₃ := (h.box hz k i).2
  have hp₁ : 0 < z i j + d i j := by linarith
  have hp₂ : 0 < z j k + d j k := by linarith
  have hp₃ : 0 < z k i + d k i := by linarith
  linarith [no_raise i j k hij hik hjk hi hj hk hp₂ hp₃,
    no_raise j k i hjk hij.symm hik.symm hj hk hi hp₃ hp₁,
    no_raise k i j hik.symm hjk.symm hij hk hi hj hp₁ hp₂]

end Upward

theorem no_obstruction (hz : HalfOptimal x z) (hn : Unsplit z)
    (hw : 3 ≤ deg x w) (hu : deg x u < 3) (hv : deg x v < 3)
    (hcorner : (neigh (halves z) w).Nonempty)
    (hwu : z w u = 1) (hwv : z w v = 1) (huv : (halves z).Adj u v) :
    (halves z).Reachable w u := by
  by_contra hdis
  obtain ⟨d,hd⟩ := Upward.exists_raise hz hn hcorner huv hdis
  have hne : w ≠ u := by intro he; rw [he] at hw; linarith
  let y := fun i j => z i j + d i j - (if i = w ∧ j = u then 1 else 0) -
    (if i = u ∧ j = w then 1 else 0)
  have hsym (i j : V) : y i j = y j i := by
    simp only [y, hz.symm i j, hd.symm i j, and_comm]
    ring
  have hdrop : y w u = 0 := by
    have hz' := hd.fixed (show z w u ≠ 1/2 by linarith)
    norm_num [y,hz',hwu,hne]
  have hdeg (i : V) : deg y i = deg z i := by
    have h := hd.row i
    unfold deg at h ⊢
    simp only [y, sum_sub_distrib, sum_add_distrib, ite_and, sum_ite_irrel,
      sum_ite_eq', mem_univ, ite_true, sum_const_zero]
    linarith
  have hle (i j : V) : y i j ≤ z i j + d i j := by
    unfold y
    split_ifs <;> linarith
  have hpos (i j : V) : 0 ≤ y i j := by
    by_cases h₁ : i = w ∧ j = u
    · rw [h₁.1,h₁.2,hdrop]
    by_cases h₂ : i = u ∧ j = w
    · rw [hsym,h₂.1,h₂.2,hdrop]
    simpa [y,h₁,h₂] using (hd.box hz i j).1
  have hsupp (i j : V) (hij : z i j = 0) : y i j = 0 := by
    have h := hd.fixed (show z i j ≠ 1/2 by linarith)
    exact le_antisymm (by simpa [h,hij] using hle i j) (hpos i j)
  have hy : PenaltyFeasible x y := by
    refine ⟨hpos,hsym,fun i j => (hle i j).trans (hd.box hz i j).2,
      fun i j h => hsupp i j (hz.support i j h),?_,?_⟩
    · intro i hi
      rw [hdeg]
      exact hz.high i hi
    · intro i j k hij hik hjk hi hj hk
      exact (add_le_add (add_le_add (hle i j) (hle j k)) (hle k i)).trans
        (hd.tri hz hn hw hu hv hwv huv hij hik hjk hi hj hk)
  have hpen : penalty y ≤ penalty z := by simp only [penalty,hdeg,le_refl]
  have hcost : cost y ≤ cost z := by simp only [cost,hdeg,le_refl]
  have hzero := hz.minimal y hy hpen hcost hsupp w u hdrop
  linarith

end Gap
