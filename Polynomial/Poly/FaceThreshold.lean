import Poly.FaceProgram
import Gap.Half

/-!
Every restriction made by the analytic reference has a small integer value.
For the penalty this uses integrality of degrees, for a coordinate it uses
half-integrality. A linear scan of the possible values finds the same point
using only feasibility queries, with no rational optimum supplied as input.
-/
namespace Poly.Face
open Finset Gap
variable {V : Type} [Fintype V] [DecidableEq V] {x z : Mat V} {D : List (V × V)}

private theorem mass_le_length (hz : PenaltyFeasible x z) (hd : Covers D x) :
    (∑ i, deg z i) ≤ (D.length : ℝ) := by
  have hw (e : V × V) (he : e ∉ D.toFinset) : z e.1 e.2 = 0 := by
    apply hz.support
    by_contra hn
    exact he (List.mem_toFinset.mpr (hd _ _ hn))
  calc
    (∑ i, deg z i) = ∑ e : V × V, z e.1 e.2 := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ e ∈ D.toFinset, z e.1 e.2 :=
      (sum_subset (subset_univ _) fun e _ he => hw e he).symm
    _ ≤ ∑ _ ∈ D.toFinset, (1 : ℝ) := sum_le_sum fun e _ => hz.capped _ _
    _ = (D.toFinset.card : ℝ) := by simp
    _ ≤ (D.length : ℝ) := by exact_mod_cast List.toFinset_card_le D

def Grid (z : Mat V) (M : ℕ) : Prop :=
  ∀ g : Goal V, ∃ a : ℕ, a ≤ cap M g ∧ val z g = (a : ℝ)

theorem half_grid (hz : HalfOptimal x z) (hd : Covers D x) :
    Grid z (limit (Fintype.card V) D) := by
  have hmass := mass_le_length hz.toPenaltyFeasible hd
  choose d hdg using hz.integral
  intro g
  cases g with
  | deviation =>
    have hl : penalty z ≤ (limit (Fintype.card V) D : ℝ) := by
      have h (i : V) : |deg z i - 2| ≤ deg z i + 2 := by
        have h0 : 0 ≤ deg z i := sum_nonneg fun j _ => hz.nonneg i j
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      refine (sum_le_sum fun i _ => h i).trans ?_
      simp [sum_add_distrib,limit]; linarith
    let p (i : V) := d i - 2 + (2 - d i)
    have he (i : V) : |deg z i - 2| = (p i : ℝ) := by
      rw [hdg]
      rcases le_total 2 (d i) with hi|hi
      · have h : (2 : ℝ) ≤ d i := by exact_mod_cast hi
        rw [abs_of_nonneg (by linarith)]
        simp [p,Nat.sub_eq_zero_of_le hi,Nat.cast_sub hi]
      · have h : (d i : ℝ) ≤ 2 := by exact_mod_cast hi
        rw [abs_of_nonpos (by linarith)]
        simp [p,Nat.sub_eq_zero_of_le hi,Nat.cast_sub hi]
    have hsum : penalty z = ((∑ i, p i : ℕ) : ℝ) := by simp [penalty,he]
    rw [hsum] at hl
    exact ⟨_, by exact_mod_cast hl, hsum⟩
  | mass =>
    have hsum : (∑ i, deg z i) = ((∑ i, d i : ℕ) : ℝ) := by simp [hdg]
    rw [hsum] at hmass
    refine ⟨∑ i, d i, ?_, hsum⟩
    exact le_trans (by exact_mod_cast hmass : (∑ i, d i) ≤ D.length) (Nat.le_add_right _ _)
  | zero e =>
    by_cases h : z e.1 e.2 = 0
    · exact ⟨0, Nat.zero_le _, by simp [val,h]⟩
    exact ⟨1, le_rfl, by simp [val,h]⟩
  | entry e =>
    rcases hz.entries e.1 e.2 with h|h|h
    · exact ⟨0, Nat.zero_le _, by simp [val,h]⟩
    · exact ⟨1, by simp [cap], by norm_num [val,h]⟩
    exact ⟨2, le_rfl, by norm_num [val,h]⟩

def region (x : Mat V) : Rows V → Set (Mat V)
  | [] => {w | PenaltyFeasible x w}
  | (g,a) :: rows => trim (region x rows) g a

def Answers (x : Mat V) (test : Test V) : Prop :=
  ∀ rows, test rows = true ↔ (region x rows).Nonempty

variable {g : Goal V} {rows : Rows V} {k : ℕ → Program V} {test : Test V}

omit [Fintype V] [DecidableEq V] in
theorem scan_finds {ns : List ℕ} {m : ℕ} (hs : ns.Pairwise (· < ·)) (hm : m ∈ ns)
    (ht : ∀ a : ℕ, test ((g,a)::rows) = true ↔ m ≤ a) :
    (scan g rows k ns).eval test = (k m).eval test := by
  induction ns with
  | nil => simp at hm
  | cons a ns ih =>
    rw [List.pairwise_cons] at hs
    rw [scan,Program.eval]
    rcases List.mem_cons.mp hm with rfl|hm
    · simp only [(ht _).mpr le_rfl,↓reduceIte]
    rw [ite_eq_right (mt (ht a).mp (not_le.mpr (hs.1 m hm)))]
    exact ih hs.2 hm

theorem read_correct {M : ℕ} {gs : List (Goal V)} (ht : Answers x test) (hgrid : Grid z M)
    (h : Best z (region x rows) gs) (q : Goal V)
    (hq : q ∈ gs ∨ (read q rows : ℝ) = val z q) :
    (read q ((program M gs rows).eval test) : ℝ) = val z q := by
  induction gs generalizing rows with
  | nil => exact hq.resolve_left (by simp)
  | cons g gs ih =>
    obtain ⟨a,ha,he⟩ := hgrid g
    have hz := h.mem
    rw [Best] at h
    have step (j : ℕ) : test ((g,j)::rows) = true ↔ a ≤ j := by
      rw [ht]
      constructor
      · rintro ⟨w,hw,hw'⟩
        have hle := (h.1 w hw).trans hw'
        rw [he] at hle
        exact_mod_cast hle
      intro hj
      exact ⟨z,hz,he.trans_le (by exact_mod_cast hj : (a : ℝ) ≤ j)⟩
    rw [program,scan_finds List.pairwise_lt_range
      (List.mem_range.mpr (Nat.lt_succ_of_le ha)) step]
    rw [he] at h
    apply ih (rows := (g,a)::rows) h.2
    by_cases hqg : q = g
    · subst q; right; simp [read,he]
    rcases hq with hq|hq
    · exact .inl ((List.mem_cons.mp hq).resolve_left hqg)
    exact .inr (by simpa [read,hqg] using hq)

def realify (a : V → V → ℚ) : Mat V := fun i j => (a i j : ℝ)

theorem decode_best (ht : Answers x test) (hd : Covers D x)
    (h : Best z {w | PenaltyFeasible x w} (stages D))
    (grid : Grid z (limit (Fintype.card V) D)) :
    realify (select (Fintype.card V) D test) = z := by
  have hz : PenaltyFeasible x z := h.mem
  funext i j
  have he := read_correct (rows := []) (gs := stages D) ht grid h (.entry (i,j)) (by
    by_cases hx : x i j = 0
    · right; simp [read,val,hz.support _ _ hx]
    left; simp [stages,hd i j hx])
  simp only [realify,select,decode,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,plan]
  simp only [val] at he
  rw [he]
  ring

theorem selected_half {G : SimpleGraph V} (hn : 4 ≤ Fintype.card V)
    (hx : Feasible G x) (hc : Capped x) (hd : Covers D x) (ht : Answers x test) :
    let z := realify (select (Fintype.card V) D test)
    HalfOptimal x z ∧ penalty z ≤ 2 * (cost x - Fintype.card V) := by
  obtain ⟨w,hw,hb⟩ := exists_penalty hn hx hc
  obtain ⟨z,hz⟩ := best_exists (penalty_compact x) ⟨w,hw⟩ (stages D)
  have ho := hz.optimal hd
  have hh := ho.halfOptimal (fun i => ho.support i i (hx.supp i i (by simp)))
  dsimp only
  rw [decode_best ht hd hz (half_grid hh hd)]
  exact ⟨hh,(ho.optimal w hw).trans hb⟩

end Poly.Face
