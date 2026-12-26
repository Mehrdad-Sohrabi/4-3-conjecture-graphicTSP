import Gap.Common

/-!
# The theta family

Three equal paths of length n + 2. The abstract vertices and edges are
encoded separately, and the counting lemmas below connect this
encoding to the symmetric-matrix cut and cost definitions in Common.
-/

noncomputable section
open Finset
namespace Gap.Theta

abbrev V (n : ℕ) := Bool ⊕ (Fin 3 × Fin (n + 1))
abbrev E (n : ℕ) := Fin 3 × Fin (n + 2)

variable {n : ℕ}

def src : V n := .inl false
def dst : V n := .inl true

def pt (b : Fin 3) (i : ℕ) : V n :=
  if i = 0 then src
  else if h : i ≤ n + 1 then .inr (b, ⟨i-1, by omega⟩)
  else dst

def height : V n → ℕ
  | .inl false => 0
  | .inl true => n+2
  | .inr (_, i) => i.val+1

def branch : V n → Fin 3
  | .inl _ => 0
  | .inr (b, _) => b

def a (e : E n) : V n := pt e.1 e.2.val
def z (e : E n) : V n := pt e.1 (e.2.val+1)

lemma height_pt (b : Fin 3) (i : ℕ) (hi : i ≤ n+2) :
    height (pt (n:=n) b i) = i := by
  unfold pt
  split_ifs <;> simp only [src, dst, height] <;> omega

lemma branch_pt (b : Fin 3) (i : ℕ) (hi : 0 < i) (hj : i ≤ n+1) :
    branch (pt (n:=n) b i) = b := by
  simp [pt, hi.ne', hj, branch]

@[simp] lemma height_a (e : E n) : height (a e) = e.2.val :=
  height_pt _ _ (by omega)
@[simp] lemma height_z (e : E n) : height (z e) = e.2.val+1 :=
  height_pt _ _ (by omega)

lemma az_ne (e : E n) : a e ≠ z e := by
  intro h
  have := congrArg height h
  simp at this

lemma az_inj {e f : E n} (ha : a e = a f) (hz : z e = z f) : e = f := by
  have hi := congrArg height ha
  simp only [height_a] at hi
  refine Prod.ext ?_ (Fin.ext hi)
  by_cases h : e.2.val = 0
  · have hb := congrArg branch hz
    unfold z at hb
    rw [branch_pt _ _ (by omega) (by omega), branch_pt _ _ (by omega) (by omega)] at hb
    exact hb
  · have hb := congrArg branch ha
    unfold a at hb
    rw [branch_pt _ _ (by omega) (by omega), branch_pt _ _ (by omega) (by omega)] at hb
    exact hb

lemma az_not_rev {e f : E n} (ha : a e = z f) (hz : z e = a f) : False := by
  have h := congrArg height ha
  have h' := congrArg height hz
  simp only [height_a, height_z] at h h'
  omega

def Adj (u v : V n) : Prop :=
  ∃ e : E n, (u = a e ∧ v = z e) ∨ (u = z e ∧ v = a e)

lemma adj_symm {u v : V n} (h : Adj u v) : Adj v u := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by tauto⟩

lemma adj_irrefl (u : V n) : ¬ Adj u u := by
  rintro ⟨e, ⟨ha,hz⟩ | ⟨hz,ha⟩⟩ <;> exact az_ne e (ha.symm.trans hz)

lemma adj_az (e : E n) : Adj (a e) (z e) := ⟨e, .inl ⟨rfl,rfl⟩⟩

def graph (n : ℕ) : SimpleGraph (V n) where
  Adj := Adj
  symm := ⟨fun _ _ => adj_symm⟩
  loopless := ⟨adj_irrefl⟩

def orient : E n ⊕ E n → V n × V n
  | .inl e => (a e, z e)
  | .inr e => (z e, a e)

lemma orient_inj : Function.Injective (orient (n:=n)) := by
  rintro (e|e) (f|f) h <;> simp only [orient, Prod.mk.injEq] at h
  · rw [az_inj h.1 h.2]
  · exact (az_not_rev h.1 h.2).elim
  · exact (az_not_rev h.2 h.1).elim
  · rw [az_inj h.2 h.1]

section Counting

variable {R : Type} [AddCommMonoid R]

lemma edgeSum (g : V n → V n → R) (hs : ∀ u v, ¬ Adj u v → g u v = 0) :
    ∑ u, ∑ v, g u v = ∑ e : E n, (g (a e) (z e) + g (z e) (a e)) := by
  let f := fun uv : V n × V n => g uv.1 uv.2
  calc
    _ = ∑ uv : V n × V n, f uv := (Fintype.sum_prod_type f).symm
    _ = ∑ uv ∈ univ.image orient, f uv := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro uv _ hu
      apply hs
      rintro ⟨e, ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩
      · exact hu (mem_image.mpr ⟨.inl e, mem_univ _, Prod.ext h₁.symm h₂.symm⟩)
      · exact hu (mem_image.mpr ⟨.inr e, mem_univ _, Prod.ext h₁.symm h₂.symm⟩)
    _ = _ := by
      rw [sum_image orient_inj.injOn, Fintype.sum_sum_type, sum_add_distrib]
      rfl

lemma sumDeg (t : V n → V n → R) (hs : ∀ u v, ¬ Adj u v → t u v = 0)
    (hy : ∀ u v, t u v = t v u) :
    ∑ u, deg t u = (∑ e : E n, t (a e) (z e)) + (∑ e : E n, t (a e) (z e)) := by
  unfold deg
  rw [edgeSum _ hs, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by rw [hy (z e) (a e)]

def crosses (S : Finset (V n)) (e : E n) : Prop := ¬ (a e ∈ S ↔ z e ∈ S)

instance (S : Finset (V n)) (e : E n) : Decidable (crosses S e) := by
  unfold crosses
  infer_instance

lemma cutEq (t : V n → V n → R) (hs : ∀ u v, ¬ Adj u v → t u v = 0)
    (hy : ∀ u v, t u v = t v u) (S : Finset (V n)) :
    cut t S = ∑ e : E n, if crosses S e then t (a e) (z e) else 0 := by
  let g := fun u v => if u ∈ S then if v ∈ Sᶜ then t u v else 0 else 0
  have he : ∀ u v, ¬ Adj u v → g u v = 0 := by
    intro u v h
    simp [g, hs _ _ h]
  calc
    _ = ∑ u, ∑ v, g u v := by
      simp only [g, cut, Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter]
    _ = _ := by
      rw [edgeSum g he]
      refine sum_congr rfl ?_
      intro e _
      by_cases h : a e ∈ S <;> by_cases h' : z e ∈ S <;>
        simp [g, h, h', crosses, hy (z e) (a e)]

end Counting

/-- Avoiding one edge still leaves a crossing of every nontrivial cut. -/
lemma crosses_avoiding (S : Finset (V n)) (hS : S.Nonempty) (hU : S ≠ univ) (e : E n) :
    ∃ f : E n, f ≠ e ∧ crosses S f := by
  by_contra! h
  have same (b : Fin 3) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n + 2)
      (hskip : b ≠ e.1 ∨ e.2.val < i ∨ j ≤ e.2.val) :
      pt b i ∈ S ↔ pt b j ∈ S := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      have hf : (b, (⟨j,by omega⟩ : Fin (n+2))) ≠ e := by
        intro he
        have h₁ : b = e.1 := congrArg Prod.fst he
        have h₂ : j = e.2.val := congrArg (fun t : E n => t.2.val) he
        grind
      have ht := h _ hf
      unfold crosses at ht
      exact (ih (by omega) (by grind)).trans (not_not.mp ht)
  obtain ⟨b,hb⟩ := exists_ne e.1
  have he : src ∈ S ↔ dst ∈ S := by
    simpa [pt] using same b 0 (n+2) (by omega) le_rfl (Or.inl hb)
  have all (u : V n) : src ∈ S ↔ u ∈ S := by
    rcases u with (_|_) | ⟨c,i⟩
    · rfl
    · exact he
    · have hi : pt (n:=n) c (i.val + 1) = .inr (c,i) := by
        simp [pt, show i.val+1 ≤ n+1 by omega]
      rw [← hi]
      by_cases hl : i.val + 1 ≤ e.2.val
      · exact same c 0 (i.val+1) (by omega) (by omega) (Or.inr (Or.inr hl))
      · apply he.trans
        symm
        simpa [show pt (n:=n) c (n+2) = dst by simp [pt]] using
          same c (i.val+1) (n+2) (by omega) le_rfl (Or.inr (Or.inl (by omega)))
  obtain ⟨u,hu⟩ := hS
  exact hU (eq_univ_of_forall fun v => (all v).mp ((all u).mpr hu))

def unit (n : ℕ) (u v : V n) : ℝ := by
  classical
  exact if Adj u v then 1 else 0

lemma unit_edge (e : E n) : unit n (a e) (z e) = 1 := by
  simp [unit, adj_az]

lemma unit_symm (u v : V n) : unit n u v = unit n v u := by
  have h : Adj u v ↔ Adj v u := ⟨adj_symm, adj_symm⟩
  unfold unit
  split_ifs <;> tauto

lemma unit_supp (u v : V n) (h : ¬ Adj u v) : unit n u v = 0 := by
  simp [unit, h]

theorem unit_feasible (n : ℕ) : Feasible (graph n) (unit n) := by
  refine ⟨unit_symm, ?_, unit_supp, ?_⟩
  · intro i j
    unfold unit
    split <;> norm_num
  · intro S hS hU
    rw [cutEq _ unit_supp unit_symm]
    obtain ⟨e, _, he⟩ := crosses_avoiding S hS hU (0,0)
    obtain ⟨f, hf, hf'⟩ := crosses_avoiding S hS hU e
    have h : ({e,f} : Finset (E n)) ⊆ univ := subset_univ _
    calc
      (2 : ℝ) = ∑ d ∈ ({e,f} : Finset (E n)),
          if crosses S d then unit n (a d) (z d) else 0 := by
        rw [sum_insert (by simpa using hf.symm), sum_singleton, ite_eq_left he, ite_eq_left hf']
        norm_num [unit_edge]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (by
        intro i _ _
        simp only [unit_edge]
        split <;> norm_num)

theorem cost_unit (n : ℕ) : cost (unit n) = 3 * (n + 2 : ℝ) := by
  rw [cost, sumDeg _ unit_supp unit_symm]
  simp [unit_edge, E]

/-- A pair of distinct edges on one branch bounds a proper interval.
Its cut consists of exactly the two edges, including at the endpoints. -/
lemma two_cut (b : Fin 3) (i j : Fin (n+2)) (hij : i < j) :
    ∃ S : Finset (V n), S.Nonempty ∧ S ≠ univ ∧
      ∀ e : E n, crosses S e ↔ e = (b,i) ∨ e = (b,j) := by
  let S := univ.filter fun v : V n => branch v = b ∧ i.val < height v ∧ height v ≤ j.val
  have mem (c : Fin 3) (k : ℕ) (hk : k ≤ n+2) :
      pt c k ∈ S ↔ c = b ∧ i.val < k ∧ k ≤ j.val := by
    simp only [S, mem_filter, mem_univ, true_and, height_pt _ _ hk]
    by_cases h : i.val < k ∧ k ≤ j.val
    · rw [branch_pt _ _ (by omega) (by omega)]
    · simp [h]
  refine ⟨S, ⟨pt b (i.val+1), (mem _ _ (by omega)).mpr ⟨rfl, by omega, by omega⟩⟩, ?_, ?_⟩
  · intro hu
    have h0 := (mem b 0 (by omega)).mp (by rw [hu]; exact mem_univ _)
    omega
  · rintro ⟨c,k⟩
    simp only [crosses, a, z, mem _ k.val (by omega), mem _ (k.val+1) (by omega), Prod.mk.injEq]
    by_cases hc : c = b
    · simp only [hc, true_and, ← Fin.val_inj]
      omega
    · simp [hc]

lemma pair_cut {R : Type} [AddCommMonoid R] (t : V n → V n → R)
    (hs : ∀ u v, ¬ Adj u v → t u v = 0) (hy : ∀ u v, t u v = t v u)
    (b : Fin 3) (i j : Fin (n+2)) (hne : i ≠ j) :
    ∃ S : Finset (V n), S.Nonempty ∧ S ≠ univ ∧
      cut t S = t (a (b,i)) (z (b,i)) + t (a (b,j)) (z (b,j)) := by
  wlog h : i < j generalizing i j
  · rw [add_comm (t (a (b, i)) (z (b, i)))]
    exact this j i hne.symm (lt_of_le_of_ne (le_of_not_gt h) hne.symm)
  obtain ⟨S,hS,hU,hc⟩ := two_cut b i j h
  refine ⟨S,hS,hU,?_⟩
  rw [cutEq _ hs hy, ← sum_filter]
  have he : univ.filter (crosses S) = {(b,i),(b,j)} := by
    ext e
    simp [hc]
  rw [he, sum_insert (by simpa using hne), sum_singleton]

lemma even_cut {t : V n → V n → ℕ} (ht : Tour (graph n) t)
    (S : Finset (V n)) : Even (cut t S) := by
  have hsum : (∑ u ∈ S, deg t u) = (∑ u ∈ S, ∑ v ∈ S, t u v) + cut t S := by
    rw [cut, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => (sum_add_sum_compl S (t u)).symm
  have he : Even (∑ u ∈ S, deg t u) := Finset.even_sum (deg t) (fun u _ => ht.even u)
  let g := fun u v => if u ∈ S then if v ∈ S then t u v else 0 else 0
  have gs : ∀ u v, ¬ Adj u v → g u v = 0 := by
    intro u v h
    simp [g, ht.supp _ _ h]
  have gy : ∀ u v, g u v = g v u := by
    intro u v
    by_cases h : u ∈ S <;> by_cases h' : v ∈ S <;> simp [g, h, h', ht.symm u v]
  have hsub : (∑ u ∈ S, ∑ v ∈ S, t u v) = ∑ u, deg g u := by
    simp only [g, deg, Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, univ_inter]
  rw [hsum, hsub, sumDeg g gs gy, Nat.even_iff] at he
  rw [Nat.even_iff]
  omega

lemma deg_src {t : V n → V n → ℕ} (ht : Tour (graph n) t) :
    deg t src = ∑ b : Fin 3, t (a (b,0)) (z (b,0)) := by
  have hdeg : deg t src = cut t {src} := by
    rw [cut, sum_singleton, compl_eq_univ_sdiff, sdiff_singleton_eq_erase]
    rw [deg, ← sum_erase_add _ _ (mem_univ src), ht.supp src src (by simp), add_zero]
  have hc (b : Fin 3) (i : Fin (n+2)) : crosses {src} (b,i) ↔ i = 0 := by
    have ha : a (b,i) = src ↔ i = 0 := by
      constructor
      · intro h
        have hi := congrArg height h
        rw [height_a] at hi
        exact Fin.ext hi
      · rintro rfl
        rfl
    have hz : z (b,i) ≠ src := by
      intro h
      have hi := congrArg height h
      rw [height_z] at hi
      exact Nat.succ_ne_zero _ hi
    simp [crosses, ha, hz]
  rw [hdeg, cutEq _ ht.supp ht.symm, Fintype.sum_prod_type]
  simp only [hc, sum_ite_eq', mem_univ, ite_true]

/-- Pair cuts force equal parity. If a branch omits an edge, the
other edges are positive and even. -/
lemma branch_bound (w : Fin (n+2) → ℕ)
    (hw : ∀ i j, i ≠ j → 0 < w i + w j ∧ Even (w i + w j)) :
    n + 2 ≤ ∑ i, w i ∧ (Even (w 0) → 2*(n+1) ≤ ∑ i, w i) := by
  by_cases h : ∃ i, w i = 0
  · obtain ⟨i,hi⟩ := h
    have he : 2*(n+1) ≤ ∑ j, w j := by
      rw [← sum_erase_add _ _ (mem_univ i), hi, add_zero]
      calc
        _ = ∑ _j ∈ univ.erase i, (2:ℕ) := by
          simp [card_erase_of_mem, Nat.mul_comm]
        _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hp,hq⟩ := hw j i (mem_erase.mp hj).1
          rw [Nat.even_iff] at hq
          omega
    exact ⟨by omega, fun _ => he⟩
  · push Not at h
    constructor
    · calc
        _ = ∑ _j : Fin (n+2), (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun j _ => Nat.one_le_iff_ne_zero.mpr (h j)
    · intro he
      rw [Nat.even_iff] at he
      calc
        _ ≤ ∑ _j : Fin (n+2), (2 : ℕ) := by simp; omega
        _ ≤ _ := by
          refine sum_le_sum fun j _ => ?_
          have hp := h j
          by_cases hj : j = 0
          · subst j
            omega
          · have hq := (hw j 0 hj).2
            rw [Nat.even_iff] at hq
            omega

/-- Every tour of the theta graph has at least 4k-2 edge copies, k=n+2. -/
theorem length_ge {t : V n → V n → ℕ} (ht : Tour (graph n) t) :
    4 * ((n:ℝ) + 2) - 2 ≤ length t := by
  let w := fun (b : Fin 3) (i : Fin (n+2)) => t (a (b,i)) (z (b,i))
  have hw (b : Fin 3) : n + 2 ≤ ∑ i, w b i ∧ (Even (w b 0) → 2*(n+1) ≤ ∑ i, w b i) := by
    apply branch_bound
    intro i j h
    obtain ⟨S,hS,hU,hcut⟩ := pair_cut t ht.supp ht.symm b i j h
    unfold w
    rw [← hcut]
    exact ⟨ht.conn _ hS hU, even_cut ht S⟩
  have he : Even (∑ b : Fin 3, w b 0) := (deg_src ht) ▸ ht.even src
  have tot : 4*n + 6 ≤ ∑ e : E n, t (a e) (z e) := by
    rw [Fintype.sum_prod_type]
    change 4*n + 6 ≤ ∑ b : Fin 3, ∑ i, w b i
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_three, Nat.even_iff] at he
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    simp only [Nat.even_iff] at h0 h1 h2
    omega
  have hreal : 4*(n:ℝ) + 6 ≤ ((∑ e : E n, t (a e) (z e) : ℕ) : ℝ) := by exact_mod_cast tot
  rw [length, sumDeg _ ht.supp ht.symm, Nat.cast_add]
  linarith

theorem lower_bound {r : ℝ} (hr : IsBound r) : 4 / 3 ≤ r := by
  by_contra! h
  have hd : 0 < 4 - 3*r := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (4 - 3*r))
  have hlarge := (div_lt_iff₀ hd).mp hn
  have hc : 4 ≤ Fintype.card (V n) := by
    simp [V]
    omega
  obtain ⟨t,ht,hcost⟩ := hr (graph n) (unit n) hc (unit_feasible n)
  rw [cost_unit] at hcost
  nlinarith [length_ge ht]

end Gap.Theta
