import Poly.Face

/-!
The initial capped LP uses one independent flow per destination. Net flows
are antisymmetric and have the same feasible capacities as bidirected arcs.
The cut-to-flow proof maximizes divergence over a compact set. Reachability
is witnessed by a direction respecting saturated inequalities, so one
positive step can be taken simultaneously on all arcs.
-/
namespace Poly.Face
open Finset Gap
variable {V : Type} [Fintype V] [DecidableEq V] {x f d : Mat V} {s t i j : V}

structure Flow (x : Mat V) (s t : V) (f : Mat V) : Prop where
  skew : ∀ a b, f a b = - f b a
  cap : ∀ a b, f a b ≤ x a b
  conserve : ∀ a, a ≠ s → a ≠ t → deg f a = 0

omit [DecidableEq V] in
theorem flow_max (hx : ∀ i j, 0 ≤ x i j) (s t : V) :
    ∃ f, Flow x s t f ∧ ∀ g, Flow x s t g → deg g s ≤ deg f s := by
  have hn : Flow x s t 0 := ⟨by simp,hx,by simp [deg]⟩
  have hd (a : V) : Continuous (fun w : Mat V => deg w a) :=
    continuous_finsetSum _ fun _ _ => continuous_apply_apply _ _
  have hclosed : IsClosed {w | Flow x s t w} := by
    apply isClosed_of_closure_subset
    intro z hz
    have ev (i j : V) : Continuous (fun w : Mat V => w i j) := continuous_apply_apply i j
    have cl {S : Set (Mat V)} (hs : IsClosed S) (h : ∀ w, Flow x s t w → w ∈ S) :
        z ∈ S := closure_minimal (fun w hw => h w hw) hs hz
    exact ⟨fun a b => cl (isClosed_eq (ev a b) (ev b a).neg) (fun _ h => h.skew a b),
      fun a b => cl (isClosed_le (ev a b) continuous_const) (fun _ h => h.cap a b),
      fun a as' at' => cl (isClosed_eq (hd a) continuous_const) (fun _ h => h.conserve a as' at')⟩
  have hc : IsCompact {w | Flow x s t w} := by
    refine (isCompact_Icc (a := fun a b => - x b a) (b := x)).of_isClosed_subset hclosed ?_
    intro w hw
    have hw' : Flow x s t w := hw
    refine ⟨fun a b => ?_,hw'.cap⟩
    change - x b a ≤ w a b
    exact (neg_le_neg (hw'.cap b a)).trans_eq (hw'.skew a b).symm
  obtain ⟨f,hf,hmax⟩ := hc.exists_isMaxOn ⟨0,hn⟩ (hd s).continuousOn
  exact ⟨f,hf,isMaxOn_iff.mp hmax⟩

def delta (i a : V) : ℝ := if a = i then 1 else 0

def Reach (x f : Mat V) (s t : V) : Prop :=
  ∃ d : Mat V, (∀ a b, d a b = -d b a) ∧
    (∀ a b, f a b = x a b → d a b ≤ 0) ∧ ∀ a, deg d a = delta s a - delta t a

theorem reach_refl (x f : Mat V) (s : V) : Reach x f s s :=
  ⟨0,by simp,by simp,by simp [deg]⟩

theorem reach_step (hr : Reach x f s i) (hl : f i j < x i j) : Reach x f s j := by
  obtain ⟨d,hsk,hc,hd⟩ := hr
  let g := fun a b => d a b + delta i a * delta j b - delta j a * delta i b
  refine ⟨g,?_,?_,?_⟩
  · intro a b
    simp only [g, hsk a b]; ring
  · intro a b h
    have h₀ : delta i a * delta j b = 0 := by
      by_cases ha : a = i
      · by_cases hb : b = j
        · subst a b; exact (hl.ne h).elim
        simp [delta,hb]
      simp [delta,ha]
    have h₁ : 0 ≤ delta j a * delta i b := by
      unfold delta; split_ifs <;> norm_num
    unfold g; linarith only [h₀,h₁,hc a b h]
  intro a
  have hδ (p : V) : ∑ b, delta p b = 1 := by simp [delta]
  simp only [deg,g,sum_sub_distrib,sum_add_distrib,← mul_sum,hδ]
  change deg d a + _ - _ = _
  rw [hd]
  ring

theorem unreachable (hne : s ≠ t) (hf : Flow x s t f)
    (hmax : ∀ g, Flow x s t g → deg g s ≤ deg f s) : ¬ Reach x f s t := by
  rintro ⟨d,hsk,hc,hd⟩
  let b := fun e : V × V =>
    if 0 < d e.1 e.2 then (x e.1 e.2 - f e.1 e.2) / d e.1 e.2 else 1
  have hb (e : V × V) : 0 < b e := by
    dsimp [b]
    split
    · rename_i hp
      exact div_pos (sub_pos.mpr ((hf.cap _ _).lt_of_ne
        (fun he => hp.not_ge (hc _ _ he)))) hp
    norm_num
  obtain ⟨e,_,hm⟩ := exists_min_image univ b ⟨(s,t),mem_univ _⟩
  let g := fun a c => f a c + b e * d a c
  have hg (a : V) : deg g a = deg f a + b e * (delta s a - delta t a) := by
    simp only [← hd,deg,g,sum_add_distrib,mul_sum]
  have hflow : Flow x s t g := by
    constructor
    · intro a c
      simp only [g,hsk a c,hf.skew a c]; ring
    · intro a c
      by_cases hp : 0 < d a c
      · have hle := hm (a,c) (mem_univ _)
        change b e ≤ (if 0 < d a c then (x a c - f a c) / d a c else 1) at hle
        rw [ite_eq_left hp,le_div_iff₀ hp] at hle
        dsimp [g]; linarith
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hb e).le
        (not_lt.mp hp))).trans (hf.cap a c)
    intro i hi hi'
    simp [hg,hf.conserve _ hi hi',delta,hi,hi']
  have hs := hmax _ hflow
  simp [hg,delta,hne] at hs
  exact (hb _).not_ge hs

theorem Flow.divergence (hf : Flow x s t f) (S : Finset V) :
    (∑ i ∈ S, deg f i) = cut f S := by
  have hsym : (∑ i ∈ S, ∑ j ∈ S, f i j) = - (∑ i ∈ S, ∑ j ∈ S, f i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hf.skew j i))
  have h0 : (∑ i ∈ S, ∑ j ∈ S, f i j) = 0 := by linarith
  rw [cut,← zero_add (∑ i ∈ S, ∑ j ∈ Sᶜ, f i j),← h0]
  simp only [← sum_add_distrib,sum_add_sum_compl,deg]

theorem Flow.crossing (hf : Flow x s t f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    deg f s = cut f S := by
  rw [← hf.divergence]
  symm
  exact sum_eq_single_of_mem s hs (fun i hi hne => hf.conserve _ hne
    (by rintro rfl; contradiction))

theorem reach_value (hne : s ≠ t) (hf : Flow x s t f)
    (hmax : ∀ g, Flow x s t g → deg g s ≤ deg f s) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ deg f s = cut x S := by
  classical
  let S := univ.filter (Reach x f s)
  have hs : s ∈ S := mem_filter.mpr ⟨mem_univ _,reach_refl x f s⟩
  have ht : t ∉ S := fun h => unreachable hne hf hmax (mem_filter.mp h).2
  refine ⟨S,hs,ht,(hf.crossing hs ht).trans ?_⟩
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact le_antisymm (hf.cap _ _) (le_of_not_gt fun h => mem_compl.mp hj
    (mem_filter.mpr ⟨mem_univ _,reach_step (mem_filter.mp hi).2 h⟩))

structure FlowRows (G : SimpleGraph V) (s : V) (x : Mat V) (w : V → Mat V) : Prop where
  symm : ∀ i j, x i j = x j i
  nonneg : ∀ i j, 0 ≤ x i j
  supp : ∀ i j, ¬ G.Adj i j → x i j = 0
  unit : Capped x
  flow : ∀ t, Flow x s t (w t)
  demand : ∀ t, t ≠ s → deg (w t) s = 2

variable {G : SimpleGraph V}

theorem flow_supply (hx : Feasible G x) (s t : V) :
    ∃ g, Flow x s t g ∧ (t ≠ s → deg g s = 2) := by
  obtain ⟨f,hf,hmax⟩ := flow_max hx.nonneg s t
  by_cases ht : t = s
  · exact ⟨f,hf,by simp [ht]⟩
  obtain ⟨S,hs,ht',hd⟩ := reach_value (Ne.symm ht) hf hmax
  have hval : 2 ≤ deg f s := by
    rw [hd]; exact hx.cuts S ⟨_,hs⟩ (by rintro rfl; simp at ht')
  have hpos : 0 < deg f s := by linarith
  let a : ℝ := 2 / deg f s
  have ha : 0 ≤ a := div_nonneg (by norm_num) hpos.le
  have ha' : a ≤ 1 := (div_le_one hpos).mpr hval
  let g := fun i j => a * f i j
  have hdeg (i) : deg g i = a * deg f i := by simp [deg,g,mul_sum]
  refine ⟨g,⟨?_,?_,?_⟩,fun _ => (hdeg s).trans (div_mul_cancel₀ _ hpos.ne')⟩
  · intro i j
    simp [g,hf.skew i j]
  · intro i j
    exact (mul_le_mul_of_nonneg_left (hf.cap i j) ha).trans
      (mul_le_of_le_one_left (hx.nonneg i j) ha')
  intro i hi hi'
  rw [hdeg,hf.conserve _ hi hi',mul_zero]

theorem flow_projection (s : V) :
    (∃ w, FlowRows G s x w) ↔ Feasible G x ∧ Capped x := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨⟨h.symm,h.nonneg,h.supp,?_⟩,h.unit⟩
    have hside (S : Finset V) (hs : s ∈ S) (t : V) (ht : t ∉ S) : 2 ≤ cut x S := by
      have hne : t ≠ s := fun he => ht (he ▸ hs)
      rw [← h.demand t hne,(h.flow t).crossing hs ht]
      exact sum_le_sum (fun i _ => sum_le_sum fun j _ => (h.flow t).cap i j)
    intro S hs hs'
    by_cases hmem : s ∈ S
    · obtain ⟨t,ht⟩ := not_forall.mp (mt eq_univ_of_forall hs')
      exact hside S hmem t ht
    obtain ⟨t,ht⟩ := hs
    have hle := hside Sᶜ (mem_compl.mpr hmem) t (by simpa)
    unfold cut at hle ⊢
    rw [compl_compl,sum_comm] at hle
    exact hle.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.symm j i)
  rintro ⟨hx,hc⟩
  choose w hw hd using flow_supply hx s
  exact ⟨w,hx.symm,hx.nonneg,hx.supp,hc,hw,hd⟩

end Poly.Face
