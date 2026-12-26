import Gap.MissingOrder
import Gap.LineCover

/-! # A tour bound charging only outdegrees in a bipolar orientation

Split off a pair at *every* vertex with at least two exits and a third
incidence. Outside connectivity is supplied by two-vertex-connectivity.
This version has no subcubic hypothesis.
-/
noncomputable section
namespace Gap.Bipolar
open Finset Labelled Missing Slots
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {a b : E → V} {t : V}

def charge (d q : ℕ) : ℕ :=
  if q = 0 then 0 else if 2 ≤ q ∧ 3 ≤ d then q else q+1

def load (G : SimpleGraph V) (a : E → V) (v : V) :=
  charge (neigh G v).card (exits a v).card

theorem local_budget (v : V) (hl : ∀ e, a e ≠ b e) (hb : Bypass a b univ)
    (hd : (inc a b v).card = (neigh G v).card) :
    ∃ (T : Finset E) (R : E → Bool),
    (T.Nonempty → PairAt a b v T) ∧
    ((exits a v).Nonempty → T.Nonempty ∨ ∃ e ∈ exits a v, R e) ∧
    ∑ e ∈ exits a v, price R e ≤ 2 * (load G a v : ℝ) := by
  by_cases h0 : exits a v = ∅
  · exact ⟨∅,fun _ => false,by simp,by simp [h0],by simp [load,charge,h0]⟩
  by_cases h : 2 ≤ (exits a v).card ∧ 3 ≤ (neigh G v).card
  · obtain ⟨T,hs,ht⟩ := exists_subset_card_eq h.1
    have hi : T ⊂ inner a b univ v := by
      simp only [Missing.inner,mem_univ,and_self,filter_true]
      exact ⟨
        (fun e he => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp (hs he)).2⟩),
        fun hsub => by have hh := card_le_card hsub;rw [ht,hd] at hh; omega⟩
    refine ⟨T,fun _ => false, fun _ => internal_pair hl hb (mem_univ _) ht hs hi,
      fun _ => .inl (card_pos.mp (by omega)),?_⟩
    simp [price,load,charge,h,card_pos.mpr (ne_empty_iff_nonempty.mp h0) |>.ne',mul_comm]
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp h0
  let R (d : E) := decide (d = e)
  have heq (d) : price R d = 2 + if d = e then 2 else 0 := by
    by_cases hh : d = e <;> norm_num [hh,R,price]
  refine ⟨∅,R,by simp, fun _ => .inr ⟨e,he,by simp [R]⟩,?_⟩
  simp [heq,he,sum_add_distrib,load,charge,h,card_pos.mpr (ne_empty_iff_nonempty.mp h0) |>.ne']
  linarith

theorem round (hb : noBridge a b) (ha : ∀ e, G.Adj (a e) (b e)) (hby : Bypass a b univ)
    (hd : ∀ v, (inc a b v).card = (neigh G v).card)
    (f : V → ℕ) (hlt : ∀ e, f (b e) < f (a e)) (hex : ∀ v, v ≠ t → ∃ e, a e = v) :
    ∃ m, Tour G m ∧ 3 * length m ≤ 2 * ∑ v, (load G a v : ℝ) := by
  have hl (e) := (ha e).ne
  choose P R hp hr hcost using fun v => local_budget v hl hby (hd v)
  let res := fun e => R (a e) e
  have legal : Legal P a b := by
    intro v hv
    obtain ⟨h₁,h₂,h₃⟩ := hp v hv
    exact ⟨h₁,fun e he => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp (h₂ he)).2⟩,h₃⟩
  obtain ⟨I,inst,p,B,hn,hs,hev,hpair,hm⟩ := joint P a b hl legal hb
  have hu (i : I) (v) (hv : v ≠ t) : ∃ e, a e = v ∧ 0 < copies res (B i) e := by
    obtain ⟨d,hd'⟩ := hex _ hv
    rcases hr v ⟨d,mem_filter.mpr ⟨mem_univ _,hd'⟩⟩ with hh|⟨e,he,hre⟩
    · obtain ⟨e,he,hbe⟩ := hpair i v hh
      exact ⟨e,(mem_filter.mp ((hp v hh).2.1 he)).2,by simp [copies,hbe]⟩
    · have hv' := (mem_filter.mp he).2
      exact ⟨e,hv',by cases hbe : B i e <;> simp [copies,hbe,res,hv',hre]⟩
  let M := fun i => matrix a b (copies res (B i))
  have hnI : (univ : Finset I).Nonempty := by
    by_contra! hh
    simp [hh] at hs
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (M i)) hnI
  refine ⟨M i,matrix_tour a b _ ha (fun v => copies_even _ _ _ (hev _ v)) t f hlt (hu i),?_⟩
  calc
    _ = (∑ j, p j) * (3 * length (M i)) := by rw [hs,one_mul]
    _ ≤ ∑ j, p j * (3 * length (M j)) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hn j)
    _ = ∑ e, price res e := by
      simp only [M,matrix_length,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun e _ => mean_price p B hs hm res e
    _ = ∑ v, ∑ e ∈ exits a v, price res e := (sum_fiberwise univ a _).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => le_trans (le_of_eq ?_) (hcost v)
      exact sum_congr rfl fun e he => by simp only [price,res,(mem_filter.mp he).2]

end Gap.Bipolar
