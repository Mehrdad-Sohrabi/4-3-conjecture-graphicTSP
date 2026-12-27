import Gap.Optimal

/-!
An analytic reference for a finite sequence of feasibility queries.

The priority order is penalty, total degree, greedily allowed zeros, then
individual doubled entries. Absolute-value signs need no extra tie-break.
On a midpoint with affine penalty, each subsequent step retains both ends.
-/
namespace Poly.Face
open Finset Gap
variable {V : Type}

inductive Goal (V : Type) where
  | deviation
  | mass
  | zero (e : V × V)
  | entry (e : V × V)
  deriving DecidableEq

abbrev Mat (V : Type) := V → V → ℝ

def stages (D : List (V × V)) : List (Goal V) :=
  .deviation :: .mass :: (D.map Goal.zero ++ D.map Goal.entry)

def Covers (D : List (V × V)) (x : Mat V) : Prop :=
  ∀ i j, x i j ≠ 0 → (i,j) ∈ D

noncomputable section
open scoped Classical
variable [Fintype V] {x z u v : Mat V} {D : List (V × V)}

def val (z : Mat V) : Goal V → ℝ
  | .deviation => penalty z
  | .mass => ∑ i, deg z i
  | .zero e => if z e.1 e.2 = 0 then 0 else 1
  | .entry e => 2 * z e.1 e.2

def trim (S : Set (Mat V)) (g : Goal V) (r : ℝ) : Set (Mat V) :=
  {w ∈ S | val w g ≤ r}

def Best (z : Mat V) (S : Set (Mat V)) : List (Goal V) → Prop
  | [] => z ∈ S
  | g :: gs => (∀ w ∈ S, val z g ≤ val w g) ∧ Best z (trim S g (val z g)) gs

variable {S : Set (Mat V)} {gs : List (Goal V)}

theorem Best.mem (h : Best z S gs) : z ∈ S := by
  induction gs generalizing S with
  | nil => exact h
  | cons g gs ih =>
    rw [Best] at h
    exact (ih h.2).1

private theorem zero_le_one (z : Mat V) (e : V × V) :
    val z (.zero e) ≤ 1 := by rw [val]; split <;> norm_num

private theorem trim_closed (g : Goal V) (r : ℝ) :
    IsClosed {w : Mat V | val w g ≤ r} := by
  have hd (i : V) : Continuous (fun w : Mat V => deg w i) :=
    continuous_finsetSum _ fun _ _ => continuous_apply_apply _ _
  cases g with
  | deviation =>
    exact isClosed_le (continuous_finsetSum _ fun i _ =>
      ((hd i).sub continuous_const).abs) continuous_const
  | mass => exact isClosed_le (continuous_finsetSum _ fun i _ => hd i) continuous_const
  | entry e => exact isClosed_le (continuous_const.mul (continuous_apply_apply _ _)) continuous_const
  | zero e =>
    by_cases h : 1 ≤ r
    · rw [show {w : Mat V | val w (.zero e) ≤ r} = Set.univ from
        Set.eq_univ_of_forall fun w => (zero_le_one w e).trans h]
      exact isClosed_univ
    by_cases h' : 0 ≤ r
    · have he : {w : Mat V | val w (.zero e) ≤ r} = {w | w e.1 e.2 = 0} := by
        ext w; simp only [Set.mem_ofPred_eq, val]; split <;> simp_all
      rw [he]
      exact isClosed_eq (continuous_apply_apply _ _) continuous_const
    have he : {w : Mat V | val w (.zero e) ≤ r} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false, val]; split <;> assumption
    rw [he]
    exact isClosed_empty

private theorem minimize (hc : IsCompact S) (hn : S.Nonempty) (g : Goal V) :
    ∃ y ∈ S, ∀ w ∈ S, val y g ≤ val w g := by
  have hd (i : V) : Continuous (fun w : Mat V => deg w i) :=
    continuous_finsetSum _ fun _ _ => continuous_apply_apply _ _
  by_cases h : ∃ e, g = .zero e
  · obtain ⟨e,rfl⟩ := h
    by_cases hz : ∃ w ∈ S, w e.1 e.2 = 0
    · obtain ⟨w,hw,he⟩ := hz
      refine ⟨w,hw,fun v _ => ?_⟩
      simp only [val,he,↓reduceIte]; split <;> norm_num
    obtain ⟨y,hy⟩ := hn
    refine ⟨y,hy,fun w hw => ?_⟩
    exact (zero_le_one y e).trans (by simp [val, show w e.1 e.2 ≠ 0 from fun h => hz ⟨w,hw,h⟩])
  have hv : Continuous (fun w => val w g) := by
    cases g with
    | deviation => exact continuous_finsetSum _ fun i _ => ((hd i).sub continuous_const).abs
    | mass => exact continuous_finsetSum _ fun i _ => hd i
    | entry e => exact continuous_const.mul (continuous_apply_apply _ _)
    | zero e => exact (h ⟨e,rfl⟩).elim
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn hn hv.continuousOn
  exact ⟨w,hw,isMinOn_iff.mp hmin⟩

theorem best_exists (hc : IsCompact S) (hn : S.Nonempty) (gs : List (Goal V)) :
    ∃ z, Best z S gs := by
  induction gs generalizing S with
  | nil => exact hn
  | cons g gs ih =>
    obtain ⟨y,hy,hm⟩ := minimize hc hn g
    have hct : IsCompact (trim S g (val y g)) := hc.inter_right (trim_closed _ _)
    obtain ⟨z,hz⟩ := ih hct ⟨y,hy,le_rfl⟩
    have he := le_antisymm hz.mem.2 (hm z hz.mem.1)
    exact ⟨z,by rw [Best,he]; exact ⟨hm,hz⟩⟩

theorem Best.front {tail : List (Goal V)} (h : Best z S (gs ++ tail)) : Best z S gs := by
  induction gs generalizing S with
  | nil => exact h.mem
  | cons g gs ih =>
    rw [List.cons_append,Best] at h
    rw [Best]
    exact ⟨h.1,ih h.2⟩

theorem Best.tie (h : Best z S gs) (hw : u ∈ S)
    (himp : ∀ g ∈ gs, val u g ≤ val z g) :
    ∀ g ∈ gs, val z g = val u g := by
  induction gs generalizing S with
  | nil => simp
  | cons g gs ih =>
    rw [Best] at h
    have hle := himp g (.head _)
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_antisymm (h.1 _ hw) hle
    exact ih h.2 ⟨hw,hle⟩ (fun b hb => himp b (.tail _ hb)) a ha

theorem Best.tie_pair (h : Best z S gs) (hu : u ∈ S) (hv : v ∈ S)
    (himp : ∀ g ∈ gs, val u g + val v g ≤ 2 * val z g) :
    ∀ g ∈ gs, val u g = val v g := by
  induction gs generalizing S with
  | nil => simp
  | cons g gs ih =>
    rw [Best] at h
    have hle := himp g (.head _)
    have lo := h.1 _ hu
    have hi := h.1 _ hv
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · linarith
    exact ih h.2 ⟨hu,by linarith⟩ ⟨hv,by linarith⟩ (fun b hb => himp b (.tail _ hb)) a ha

private theorem mass_midpoint (h : ∀ i j, u i j + v i j = 2 * z i j) :
    val u .mass + val v .mass = 2 * val z .mass := by
  simp only [val,deg,← sum_add_distrib,h,mul_sum]

theorem Best.optimal (h : Best z {w | PenaltyFeasible x w} (stages D))
    (hd : Covers D x) : PenaltyOptimal x z := by
  have hz : PenaltyFeasible x z := h.mem
  have hs := h
  rw [stages,Best,Best] at hs
  have hp (w) (hw : PenaltyFeasible x w) : penalty z ≤ penalty w := hs.1 w hw
  have hc (w) (hw : PenaltyFeasible x w) (hpw : penalty w ≤ penalty z) :
      cost z ≤ cost w := div_le_div_of_nonneg_right (hs.2.1 w ⟨hw,hpw⟩) (by norm_num)
  refine ⟨hz,hp,hc,?_,?_⟩
  · intro w hw hw' hw'' sub i j hzero
    by_cases hx : x i j = 0
    · exact hz.support _ _ hx
    have he : ∀ g ∈ D.map Goal.zero, val z g = val w g := by
      apply hs.2.2.front.tie (u := w)
      · refine ⟨⟨hw,hw'⟩,?_⟩
        unfold cost at hw''
        simp only [val]; linarith
      intro g hg
      obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hg
      by_cases h0 : z a b = 0
      · simp [val,h0,sub a b h0]
      simpa [val,h0] using zero_le_one w (a,b)
    have hei := he _ (List.mem_map.mpr ⟨(i,j),hd i j hx,rfl⟩)
    by_contra hne
    norm_num [val,hne,hzero] at hei
  · intro u v hu hv hm hpen
    have he : ∀ g ∈ stages D, val u g = val v g := by
      apply h.tie_pair (u := u) (v := v) hu hv
      intro g _
      cases g with
      | deviation => exact hpen
      | mass => exact (mass_midpoint hm).le
      | entry e => simp only [val]; linarith only [hm e.1 e.2]
      | zero e =>
        by_cases hh : z e.1 e.2 = 0
        · have h0 : u e.1 e.2 = 0 ∧ v e.1 e.2 = 0 := by
            constructor <;> linarith only [hm e.1 e.2,hh,hu.nonneg e.1 e.2,hv.nonneg e.1 e.2]
          simp [val,hh,h0]
        have hu' := zero_le_one u e
        have hv' := zero_le_one v e
        rw [show val z (.zero e) = 1 by simp [val,hh]]
        linarith
    funext i j
    by_cases hx : x i j = 0
    · rw [hu.support _ _ hx,hv.support _ _ hx]
    have he' := he (.entry (i,j)) (by simp [stages,hd i j hx])
    simp only [val] at he'
    linarith

end
end Poly.Face
