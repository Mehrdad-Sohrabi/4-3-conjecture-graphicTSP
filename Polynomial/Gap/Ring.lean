import Gap.Cover
import Gap.Rank
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Section 4: alternating an odd ring at a prescribed vertex

Suppose the half-edge graph is 2-regular off its isolates and has rigid
incidence equations. Delete one row from the incidence system. The rank
bound yields a nonzero perturbation preserving all other rows. Taking
signs gives an integer perturbation whose row sum at the distinguished
vertex is nonzero and even, hence ±2. Rigidity then forces the normalized
real perturbation to be half-integral. This avoids choosing cyclic orders.
-/

noncomputable section
namespace Gap.Ring
open Finset Gap.Slots
open scoped Classical
variable {V : Type} [Fintype V] {F : SimpleGraph V} {w : V} {d : V → V → ℝ}

def Cycles (F : SimpleGraph V) : Prop :=
  ∀ i, (neigh F i).card = 0 ∨ (neigh F i).card = 2

/-- The signed change applied to the half-edges. Adding it removes
the two half-edges at w. Subtracting it rounds both of them up. -/
structure Elimination (F : SimpleGraph V) (w : V) (d : V → V → ℝ) : Prop where
  symm : ∀ i j, d i j = d j i
  supp : ∀ i j, ¬ F.Adj i j → d i j = 0
  root : deg d w = -1
  others : ∀ i, i ≠ w → deg d i = 0
  entries : ∀ i j, d i j = 0 ∨ d i j = 1/2 ∨ d i j = -(1/2)
  drop : ∀ j, F.Adj w j → d w j = -(1/2)
  full : ∀ i, (∃ j, d i j ≠ 0) → ∀ k, F.Adj i k → d i k ≠ 0

/-- Removing one incidence equation leaves strictly fewer rows than variables. -/
private theorem nonzero (hc : Cycles F) (hw : (neigh F w).Nonempty) :
    ∃ d : V → V → ℝ, (∀ i j, d i j = d j i) ∧
      (∀ i j, ¬ F.Adj i j → d i j = 0) ∧ (∀ i, i ≠ w → deg d i = 0) ∧ d ≠ 0 := by
  let z := fun i j => if F.Adj i j then (1/2 : ℝ) else 0
  have hs (i j) : z i j = z j i := by simp only [z, F.adj_comm i j]
  have h0 (i) : z i i = 0 := by simp [z]
  have hf (i j) : Frac (z i j) ↔ F.Adj i j := by
    by_cases h : F.Adj i j <;> norm_num [Frac,z,h]
  let A := univ.filter fun i => (neigh F i).Nonempty
  have mem (i) : i ∈ A ↔ (neigh F i).Nonempty := by simp [A]
  have hwA := (mem w).mpr hw
  have heq : (∑ i, (fracRow z i).card) = 2 * A.card := by
    calc
      _ = ∑ i, if i ∈ A then 2 else 0 := by
        apply sum_congr rfl
        intro i _
        have he : fracRow z i = neigh F i := by ext j; simp [hf]
        rw [he]
        rcases hc i with h|h
        · have ha : i ∉ A := by rw [mem, ← card_pos, h]; simp
          simp [h,ha]
        · have ha : i ∈ A := (mem i).mpr (card_pos.mp (by omega))
          simp [h,ha]
      _ = _ := by rw [← sum_filter]; simp [mul_comm]
  let L : (V → V → ℝ) →ₗ[ℝ] (↥(A.erase w) → ℝ) := {
    toFun := fun y i => deg y i.val
    map_add' := by intro y t; funext i; simp [deg,sum_add_distrib]
    map_smul' := by intro c y; funext i; simp [deg,mul_sum] }
  by_contra! h
  have hb := fractional_rank_bound hs h0 L (by
    intro y hy ht hl
    have hsup (i j) (hne : ¬ F.Adj i j) : y i j = 0 :=
      ht i j (mt (hf i j).mp hne)
    apply h y hy hsup
    intro i hi
    by_cases ha : i ∈ A
    · exact congrFun hl ⟨i, mem_erase.mpr ⟨hi, ha⟩⟩
    · apply sum_eq_zero
      intro j _
      exact hsup i j (fun hij => ha ((mem i).mpr ⟨j,mem_neigh.mpr hij⟩)))
  rw [heq, Fintype.card_coe, card_erase_of_mem hwA] at hb
  have hp := card_pos.mpr (show A.Nonempty from ⟨_,hwA⟩)
  omega

/-- A supported real matrix giving one unit of deficit at w. -/
theorem solve (hc : Cycles F) (hr : Rigid F) (hw : (neigh F w).Nonempty) :
    ∃ d : V → V → ℝ, (∀ i j, d i j = d j i) ∧ (∀ i j, ¬ F.Adj i j → d i j = 0) ∧
      deg d w = -1 ∧ ∀ i, i ≠ w → deg d i = 0 := by
  obtain ⟨y,hs,hf,hd,hn⟩ := nonzero hc hw
  have h : deg y w ≠ 0 := by
    intro hz
    exact hn (hr y hs hf (fun i => if hi : i = w then hi.symm ▸ hz else hd i hi))
  let D := fun i j => -(y i j) / deg y w
  have hrow (i : V) : deg D i = -(deg y i) / deg y w := by
    simp only [D, deg, ← sum_div, sum_neg_distrib]
  refine ⟨D, fun i j => by simp only [D, hs i j],
    fun i j hij => by simp [D,hf i j hij], ?_, ?_⟩
  · rw [hrow, neg_div, div_self h]
  · intro i hi
    rw [hrow, hd i hi, neg_zero, zero_div]

private theorem row_sum {R : Type} [AddCommMonoid R] {y : V → V → R}
    (hf : ∀ i j, ¬ F.Adj i j → y i j = 0) (i : V) :
    deg y i = ∑ j ∈ neigh F i, y i j :=
  (sum_subset (subset_univ _) fun j _ hj => hf i j (mt mem_neigh.mpr hj)).symm

private def sign (x : ℝ) : ℤ := if x < 0 then -1 else if 0 < x then 1 else 0

private theorem sign_neg (x : ℝ) : sign (-x) = -sign x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sign, h, not_lt.mpr h.le]
  · simp [h, sign]
  · simp [sign, h, not_lt.mpr h.le]

private theorem sign_zero {x : ℝ} : sign x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sign, h, h.ne]
  · simp [h, sign]
  · simp [sign, h, h.ne', not_lt.mpr h.le]

private theorem even_total (y : V → V → ℤ) (hs : ∀ i j, y i j = y j i)
    (h0 : ∀ i, y i i = 0) : Even (∑ i, deg y i) := by
  let f := Fintype.equivFin V
  let b := fun i j => if f i < f j then y i j else 0
  have he (i j : V) : y i j = b i j + b j i := by
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · simp [b, h, not_lt.mpr h.le]
    · obtain rfl := f.injective h
      simp [b,h0]
    · simp [b, h, not_lt.mpr h.le, hs j i]
  refine ⟨∑ i, ∑ j, b i j, ?_⟩
  simp only [deg, he, sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => b j i)]

private theorem two_negative {a b : ℝ} (hs : a + b = -1)
    (he : Even (sign a + sign b)) (hn : sign a + sign b ≠ 0) :
    sign a = -1 ∧ sign b = -1 := by
  rw [Int.even_iff] at he
  unfold sign at *
  split_ifs at * <;> first | omega | linarith

/-- Rigidity fixes the magnitude of every nonzero entry to one half. -/
theorem of_solution (hc : Cycles F) (hr : Rigid F) (hw : (neigh F w).Nonempty)
    (hs : ∀ i j, d i j = d j i) (hf : ∀ i j, ¬ F.Adj i j → d i j = 0)
    (hd : deg d w = -1) (hz : ∀ i, i ≠ w → deg d i = 0) : Elimination F w d := by
  let s := fun i j => sign (d i j)
  have ss (i j) : s i j = s j i := by simp only [s, hs i j]
  have sf (i j) (h : ¬ F.Adj i j) : s i j = 0 := sign_zero.mpr (hf i j h)
  have sz (i) (hi : i ≠ w) : deg s i = 0 := by
    rw [row_sum sf]
    rcases hc i with h|h
    · rw [card_eq_zero.mp h, sum_empty]
    · obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h
      have ht := hz i hi
      rw [row_sum hf, he, sum_insert (by simpa using hab), sum_singleton] at ht
      have hneg : d i a = -d i b := by linarith
      rw [he, sum_insert (by simpa using hab), sum_singleton]
      simp [s, hneg, sign_neg]
  have heven : Even (deg s w) := by
    have ht := even_total s ss (fun i => sf i i (by simp))
    rw [sum_eq_single_of_mem w (mem_univ _) (fun i _ hi => sz i hi)] at ht
    exact ht
  have hcast (i : V) : (∑ j, (s i j : ℝ)) = ((deg s i : ℤ) : ℝ) := by simp [deg]
  have hn : deg s w ≠ 0 := by
    intro h
    have hzero : (fun i j => (s i j : ℝ)) = 0 := by
      apply hr
      · intro i j; rw [ss i j]
      · intro i j hij; simp [sf i j hij]
      · intro i
        have hi : deg s i = 0 := if hi : i = w then hi.symm ▸ h else sz i hi
        unfold deg
        rw [hcast, hi, Int.cast_zero]
    have hz' : d = 0 := by
      funext i j
      have he : (s i j : ℝ) = 0 := congrFun (congrFun hzero i) j
      exact sign_zero.mp (show s i j = 0 by exact_mod_cast he)
    simp [hz', deg] at hd
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp
    ((hc w).resolve_left (card_pos.mpr hw).ne')
  have hw' : d w a + d w b = -1 := by
    simpa [row_sum hf, he, hab] using hd
  have hsw : deg s w = sign (d w a) + sign (d w b) := by
    rw [row_sum sf, he, sum_insert (by simpa using hab), sum_singleton]
  rw [hsw] at heven hn
  obtain ⟨ha,hb⟩ := two_negative hw' heven hn
  have hroot : deg s w = -2 := by rw [hsw,ha,hb]; norm_num
  have hdiff : (fun i j => d i j - (s i j : ℝ) / 2) = 0 := by
    apply hr
    · intro i j; rw [hs i j, ss i j]
    · intro i j hij; simp [sf i j hij, hf i j hij]
    · intro i
      rw [deg, sum_sub_distrib, ← sum_div, hcast]
      change deg d i - ((deg s i : ℤ) : ℝ) / 2 = 0
      by_cases hi : i = w
      · rw [hi, hd, hroot]
        norm_num
      · rw [hz i hi, sz i hi]
        norm_num
  have hval (i j) : d i j = (s i j : ℝ) / 2 :=
    sub_eq_zero.mp (congrFun (congrFun hdiff i) j)
  have hdrop (j : V) (hj : F.Adj w j) : d w j = -(1/2) := by
    have hj' := mem_neigh.mpr hj
    rw [he,mem_insert,mem_singleton] at hj'
    rw [hval]
    rcases hj' with rfl|rfl <;> norm_num [s,ha,hb]
  refine ⟨hs,hf,hd,hz,?_,hdrop,?_⟩
  · intro i j
    rw [hval]
    unfold s sign
    split_ifs <;> norm_num
  · rintro i ⟨j,hj⟩ k hk hk0
    by_cases hi : i = w
    · rw [hi] at hk hk0
      linarith [hdrop k hk]
    have haj : F.Adj i j := by_contra fun h => hj (hf i j h)
    have hjk : j ≠ k := by rintro rfl; contradiction
    have hsub : ({j,k} : Finset V) ⊆ neigh F i :=
      insert_subset (mem_neigh.mpr haj) (singleton_subset_iff.mpr (mem_neigh.mpr hk))
    have hrow := hz i hi
    have heq : ({j,k} : Finset V) = neigh F i := by
      apply eq_of_subset_of_card_le hsub
      rw [card_pair hjk]
      rcases hc i with h|h <;> omega
    rw [row_sum hf, ← heq, sum_insert (by simpa using hjk), sum_singleton, hk0, add_zero] at hrow
    exact hj hrow

theorem exists_elimination (hc : Cycles F) (hr : Rigid F) (hw : (neigh F w).Nonempty) :
    ∃ d, Elimination F w d := by
  obtain ⟨d, hs, hf, hd, hz⟩ := solve hc hr hw
  exact ⟨d, of_solution hc hr hw hs hf hd hz⟩

/-- The operation changes exactly the ring containing w. -/
theorem Elimination.support_iff (h : Elimination F w d) (hr : Rigid F) (i j : V) :
    d i j ≠ 0 ↔ F.Adj i j ∧ F.Reachable w i := by
  constructor
  · intro hij
    refine ⟨by_contra (fun hn => hij (h.supp i j hn)), ?_⟩
    by_contra hn
    let q : V → V → ℝ := fun a b => if F.Reachable w a then 0 else d a b
    have hq : q = 0 := by
      apply hr
      · intro a b
        by_cases hab : F.Adj a b
        · have he : F.Reachable w a ↔ F.Reachable w b :=
            ⟨fun t => t.trans hab.reachable, fun t => t.trans hab.symm.reachable⟩
          simp only [q,he,h.symm a b]
        · simp [q,h.supp a b hab,h.symm b a]
      · intro a b hab
        simp [q,h.supp a b hab]
      · intro a
        by_cases ha : F.Reachable w a
        · simp [deg,q,ha]
        · have hne : a ≠ w := by rintro rfl; exact ha .rfl
          simpa [deg,q,ha] using h.others a hne
    have hz := congrFun (congrFun hq i) j
    exact hij (by simpa [q,hn] using hz)
  · rintro ⟨hij,hw⟩
    apply h.full i _ j hij
    rw [SimpleGraph.reachable_iff_reflTransGen] at hw
    clear hij
    induction hw with
    | refl =>
      by_contra! hz
      have ht := h.root
      simp [deg,hz] at ht
    | @tail a b _ hab ih =>
      exact ⟨a, by rw [h.symm b a]; exact h.full a ih b hab⟩

/-- Half-edge graph after the operation. -/
def residual (F : SimpleGraph V) (w : V) : SimpleGraph V where
  Adj i j := F.Adj i j ∧ ¬ F.Reachable w i
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (h'.trans h.1.symm.reachable)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem residual_rings {G : SimpleGraph V} (h : Rings G F) (w : V) :
    Rings G (residual F w) := by
  refine ⟨fun _ _ hij => h.host hij.1, ?_, ?_⟩
  · intro i
    by_cases hi : F.Reachable w i
    · have he : neigh (residual F w) i = ∅ := by ext j; simp [residual,hi]
      exact Or.inl (by rw [he,card_empty])
    · have he : neigh (residual F w) i = neigh F i := by ext j; simp [residual,hi]
      rw [he]
      exact h.degrees i
  · intro y hs hf hz
    exact h.rigid y hs (fun i j hij => hf i j fun h' => hij h'.1) hz

theorem Elimination.residual_iff (h : Elimination F w d) (hr : Rigid F) (i j : V) :
    (residual F w).Adj i j ↔ F.Adj i j ∧ d i j = 0 := by
  change F.Adj i j ∧ ¬ F.Reachable w i ↔ _
  have hiff := h.support_iff hr i j
  tauto

theorem Elimination.degree_change (h : Elimination F w d) (z : V → V → ℝ) (v : V) :
    deg (z + d) v = if v = w then deg z v - 1 else deg z v := by
  have he : deg (z + d) v = deg z v + deg d v := by simp [deg,sum_add_distrib]
  by_cases hv : v = w
  · rw [he, hv, h.root, sub_eq_add_neg, ite_eq_left rfl]
  · simp [he,hv,h.others v hv]

/-- Each ordinary elimination at a high vertex pays for one marked vertex. -/
theorem Elimination.penalty_drop (h : Elimination F w d) {z : V → V → ℝ}
    (hw : 3 ≤ deg z w) : penalty (z+d) + 1 = penalty z := by
  have he : penalty z - penalty (z+d) = 1 := by
    rw [penalty, penalty, ← sum_sub_distrib, sum_eq_single_of_mem w (mem_univ _)]
    · rw [h.degree_change, ite_eq_left rfl, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · intro v _ hv; simp [h.degree_change,hv]
  linarith

theorem Elimination.alternate (h : Elimination F w d) (hc : Cycles F)
    {i j k : V} (hi : i ≠ w) (hij : F.Adj i j) (hik : F.Adj i k) (hjk : j ≠ k) :
    d i j + d i k = 0 := by
  have hsub : ({j,k} : Finset V) ⊆ neigh F i :=
    insert_subset (mem_neigh.mpr hij) (singleton_subset_iff.mpr (mem_neigh.mpr hik))
  have heq : ({j,k} : Finset V) = neigh F i := by
    apply eq_of_subset_of_card_le hsub
    rw [card_pair hjk]
    rcases hc i with h'|h' <;> omega
  have hrow := h.others i hi
  rw [row_sum h.supp, ← heq, sum_insert (by simpa using hjk), sum_singleton] at hrow
  exact hrow


section
variable {z : V → V → ℝ}

/-- Adding the signed change removes all and only the designated half-edges. -/
theorem Elimination.half_after (h : Elimination F w d) (hr : Rigid F)
    (hh : ∀ i j, F.Adj i j ↔ z i j = 1/2) (i j : V) :
    (residual F w).Adj i j ↔ (z+d) i j = 1/2 := by
  rw [h.residual_iff hr, Pi.add_apply, Pi.add_apply]
  by_cases hij : F.Adj i j
  · simp [hij, (hh i j).mp hij]
  · rw [h.supp i j hij, add_zero, ← hh]; simp [hij]

theorem Elimination.entries_after (h : Elimination F w d)
    (hh : ∀ i j, F.Adj i j ↔ z i j = 1/2)
    (hv : ∀ i j, z i j = 0 ∨ z i j = 1/2 ∨ z i j = 1) (i j : V) :
    (z+d) i j = 0 ∨ (z+d) i j = 1/2 ∨ (z+d) i j = 1 := by
  by_cases hij : F.Adj i j
  · rcases h.entries i j with H|H|H <;> norm_num [H,(hh i j).mp hij]
  · simpa [h.supp i j hij] using hv i j

private theorem triangle_increase (h : Elimination F w d) (hc : Cycles F)
    (hh : ∀ i j, F.Adj i j ↔ z i j = 1/2)
    (hv : ∀ i j, z i j = 0 ∨ z i j = 1/2 ∨ z i j = 1)
    {i j k : V} (hik : i ≠ k) (hjk : j ≠ k)
    (ht : z i j + z j k + z k i ≤ 2) (hp : 0 < d i j) :
    (z+d) i j + (z+d) j k + (z+d) k i ≤ 2 := by
  have hij : F.Adj i j := by_contra fun hn => hp.ne' (h.supp i j hn)
  have he : d i j = 1/2 := by rcases h.entries i j with H|H|H <;> linarith
  have hj : j ≠ w := by
    rintro rfl
    rw [h.symm, h.drop i hij.symm] at hp
    norm_num at hp
  have hi : i ≠ w := by
    rintro rfl
    rw [h.drop j hij] at hp
    norm_num at hp
  have hr (u a b : V) (hu : u ≠ w) (ha : F.Adj u a) (hb : a ≠ b)
      (hd : d u a = 1/2) :
      d u b = if F.Adj u b then -(1/2) else 0 := by
    split
    · rename_i hadj; linarith [h.alternate hc hu ha hadj hb]
    · exact h.supp u b (by assumption)
  have h₁ := hr j i k hj hij.symm hik ((h.symm j i).trans he)
  have h₂ := (h.symm k i).trans (hr i j k hi hij hjk he)
  rw [hh] at h₁
  rw [F.adj_comm, hh] at h₂
  have h₃ := (hh i j).mp hij
  simp only [Pi.add_apply, he,h₁,h₂,h₃]
  rcases hv j k with h₄|h₄|h₄ <;> rcases hv k i with h₅|h₅|h₅ <;>
    norm_num [h₄,h₅]
  linarith

/-- Every triangle inequality valid before ordinary elimination stays valid.
If a raised half-edge meets another half-edge, that other edge drops to zero. -/
theorem Elimination.triangle (h : Elimination F w d) (hc : Cycles F)
    (hh : ∀ i j, F.Adj i j ↔ z i j = 1/2)
    (hv : ∀ i j, z i j = 0 ∨ z i j = 1/2 ∨ z i j = 1)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : z i j + z j k + z k i ≤ 2) :
    (z+d) i j + (z+d) j k + (z+d) k i ≤ 2 := by
  by_cases hp : 0 < d i j
  · exact triangle_increase h hc hh hv hik hjk ht hp
  by_cases hq : 0 < d j k
  · linarith [triangle_increase h hc hh hv hij.symm hik.symm (by linarith) hq]
  by_cases hr : 0 < d k i
  · linarith [triangle_increase h hc hh hv hjk.symm hij (by linarith) hr]
  simp only [Pi.add_apply]
  linarith
end


/-- In particular, algebraic rigidity certifies an odd number of vertices
in every ring. The edges whose entries increase form a matching covering
all vertices of this component except the designated vertex. -/
theorem odd_component (hc : Cycles F) (hr : Rigid F) (hw : (neigh F w).Nonempty) :
    Odd (univ.filter (fun i => F.Reachable w i)).card := by
  obtain ⟨d, hd⟩ := exists_elimination hc hr hw
  let A := univ.filter fun i => F.Reachable w i
  let y := fun i j => if d i j = 1/2 then (1 : ℤ) else 0
  have mem (i : V) : i ∈ A ↔ F.Reachable w i := by simp [A]
  have hwA := (mem w).mpr .rfl
  have yf (i j) (h : ¬ F.Adj i j) : y i j = 0 := by norm_num [y, hd.supp i j h]
  have he := even_total y (fun i j => by simp only [y,hd.symm i j]) (fun i => yf i i (by simp))
  have hrow (i : V) : deg y i = if i ∈ A.erase w then 1 else 0 := by
    by_cases hi : i = w
    · subst i
      rw [row_sum yf, ite_eq_right (notMem_erase _ _)]
      exact sum_eq_zero fun j hj => by norm_num [y, hd.drop _ (mem_neigh.mp hj)]
    by_cases ha : i ∈ A
    · rw [ite_eq_left (mem_erase.mpr ⟨hi,ha⟩)]
      have hrch := (mem i).mp ha
      have hne : (neigh F i).Nonempty := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hrch
        cases hrch with
        | refl => exact hw
        | tail _ hij => exact ⟨_,mem_neigh.mpr hij.symm⟩
      obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp ((hc i).resolve_left (card_pos.mpr hne).ne')
      have ha' : F.Adj i a := mem_neigh.mp (by rw [heq]; simp)
      have hb' : F.Adj i b := mem_neigh.mp (by rw [heq]; simp)
      have hsign := hd.alternate hc hi ha' hb' hab
      have hn := (hd.support_iff hr i a).mpr ⟨ha',hrch⟩
      rw [row_sum yf, heq, sum_insert (by simpa using hab), sum_singleton]
      rcases hd.entries i a with h|h|h
      · contradiction
      · have ht : d i b = -(1/2) := by linarith
        norm_num [y,h,ht]
      · have ht : d i b = 1/2 := by linarith
        norm_num [y,h,ht]
    · rw [ite_eq_right (by simp [ha])]
      apply sum_eq_zero
      intro j _
      have hj : d i j = 0 := by_contra fun h => ha ((mem i).mpr ((hd.support_iff hr i j).mp h).2)
      norm_num [y,hj]
  simp_rw [hrow] at he
  rw [← sum_filter] at he
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one] at he
  rw [Int.even_iff,card_erase_of_mem hwA] at he
  have hpos := card_pos.mpr (show A.Nonempty from ⟨_,hwA⟩)
  change Odd A.card
  rw [Nat.odd_iff]
  omega

end Gap.Ring
