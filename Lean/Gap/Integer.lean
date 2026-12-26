import Gap.Reduction

/-! # Integer subtour points
This covers arbitrary degrees, cut vertices and bridges, with no capping.
Every copy gets a separate label, oriented toward a lower-ranked vertex.
-/
noncomputable section
open Finset
open scoped Classical
namespace Gap
open Labelled
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def rel (m : V → V → ℕ) : V → V → ℝ := fun i j => m i j

omit [DecidableEq V] in
theorem cost_rel (m : V → V → ℕ) : cost (rel m) = length m := by
  simp [cost,rel,length,deg]

namespace Integer
variable {m : V → V → ℕ} (h : Feasible G (rel m))
include h

theorem sym (i j : V) : m i j = m j i := by exact_mod_cast (show (m i j : ℝ) = m j i from h.symm i j)
theorem supp (i j : V) (ha : ¬ G.Adj i j) : m i j = 0 :=
  Nat.cast_eq_zero (R:=ℝ) |>.mp (h.supp _ _ ha)
theorem cuts (A : Finset V) (ha : A.Nonempty) (han : A ≠ univ) : 2 ≤ cut m A := by
  have := h.cuts A ha han
  unfold cut rel at *
  exact_mod_cast this

theorem lower (hn : 2 ≤ Fintype.card V) (i : V) : 2 ≤ deg m i := by
  have := h.two_le_deg hn i
  unfold deg rel at *
  exact_mod_cast this

theorem ordering (hn : 2 ≤ Fintype.card V) :
    ∃ (r : V) (f : V → ℕ), Function.Injective f ∧
      ∀ v, v ≠ r → ∃ u, 0 < m v u ∧ f u < f v := by
  let H : SimpleGraph V :=
    { Adj := fun u v => 0 < m u v
      symm := ⟨fun u v hu => by rwa [sym h]⟩
      loopless := ⟨fun u => by simp [supp h u u (by simp)]⟩ }
  have hh : Feasible H (rel m) := by
    refine ⟨h.symm,h.nonneg,?_,h.cuts⟩
    intro u v huv
    have hz : m u v = 0 := Nat.eq_zero_of_not_pos huv
    simp [rel,hz]
  have hg := hh.connected (by omega)
  obtain ⟨r⟩ := hg.nonempty
  have hw (u : V) : ∃ n : ℕ, ∃ w : H.Walk u r, w.length = n := by
    obtain ⟨w⟩ := hg u r
    exact ⟨_, w, rfl⟩
  let d (u : V) := Nat.find (hw u)
  let idx := Fintype.equivFin V
  let f (u : V) := d u * Fintype.card V + (idx u).val
  have step (u v : V) (hd : d u < d v) : f u < f v := by
    have hmul := Nat.mul_le_mul_right (Fintype.card V) hd
    rw [Nat.succ_mul] at hmul
    unfold f
    omega
  refine ⟨r,f,?_,?_⟩
  · intro u v huv
    have he : d u = d v := le_antisymm (not_lt.mp fun lt => (step v u lt).ne huv.symm)
      (not_lt.mp fun lt => (step u v lt).ne huv)
    simp only [f,he,add_right_inj] at huv
    exact idx.injective (Fin.ext huv)
  intro u hu
  obtain ⟨w, hw'⟩ : ∃ w : H.Walk u r, w.length = d u := Nat.find_spec (hw u)
  cases w with
  | nil => exact absurd rfl hu
  | @cons _ v _ huv w =>
    have hv : d v ≤ w.length := Nat.find_min' (hw v) ⟨w,rfl⟩
    exact ⟨v,huv,step _ _ (by rw [SimpleGraph.Walk.length_cons] at hw'; omega)⟩

theorem label (hn : 2 ≤ Fintype.card V) :
    ∃ (E : Type) (_ : Fintype E) (a b : E → V) (r : V) (f : V → ℕ),
      m = matrix a b (fun _ => 1) ∧ (∀ e, G.Adj (a e) (b e)) ∧
      (∀ e, f (b e) < f (a e)) ∧ (∀ v, v ≠ r → ∃ e, a e = v) := by
  obtain ⟨r,f,hf,hdown⟩ := ordering h hn
  let n := fun i j => if f j < f i then m i j else 0
  let E := Σ i, Σ j, Fin (n i j)
  let a := fun e : E => e.fst
  let b := fun e : E => e.snd.fst
  have he (e : E) : f (b e) < f (a e) ∧ 0 < m (a e) (b e) := by
    have hp : 0 < n (a e) (b e) := Nat.zero_lt_of_lt e.snd.snd.isLt
    unfold n at hp
    split at hp <;> grind
  refine ⟨E,inferInstance,a,b,r,f,?_,fun e => Classical.byContradiction fun ho =>
    (he e).2.ne' (supp h _ _ ho),fun e => (he e).1,?_⟩
  · funext i j
    rw [matrix, Fintype.sum_sigma]
    simp only [Fintype.sum_sigma, sum_add_distrib, a, b]
    change m i j = (∑ u, ∑ v, ∑ _ : Fin (n u v), if j = v then if i = u then (1:ℕ) else 0 else 0) +
      ∑ u, ∑ v, ∑ _ : Fin (n u v), if j = u then if i = v then (1:ℕ) else 0 else 0
    have sc (k c : ℕ) : ∑ _ : Fin k, c = k * c := by simp
    simp only [sc,mul_ite,mul_one,mul_zero]
    simp only [sum_ite_irrel,sum_ite_eq,mem_univ,ite_true,sum_const_zero,n]
    by_cases hij : i = j
    · subst j
      simp [supp h i i (by simp)]
    have := hf.ne hij
    rw [sym h j i]
    split_ifs <;> omega
  · intro v hv
    obtain ⟨u,hm,hu⟩ := hdown v hv
    exact ⟨⟨v,u,⟨0,by simpa [n,hu] using hm⟩⟩,rfl⟩

variable {E : Type} [Fintype E] {a b : E → V}

theorem bridgeless (he : m = matrix a b (fun _ => 1)) : noBridge a b := by
  classical
  intro A e ha hb
  by_contra! hc
  have hcut := cuts h A ⟨_,ha⟩ (by intro he; exact hb (by rw [he];simp))
  rw [he,cut] at hcut
  have ho (i j : V) (hi : i ∈ A) (hj : j ∈ Aᶜ) :
      matrix a b (fun _ => 1) i j = if j = b e then if i = a e then 1 else 0 else 0 := by
    unfold matrix
    rw [sum_eq_single e]
    · have : j ≠ a e := ne_of_mem_of_not_mem ha (mem_compl.mp hj) |>.symm
      simp [this]
    · intro d _ hne
      have := hc d hne
      have := mem_compl.mp hj
      split_ifs <;> grind
    simp
  have he' : ∑ i ∈ A, ∑ j ∈ Aᶜ, matrix a b (fun _ => 1) i j = 1 := by
    rw [sum_congr rfl (fun i hi => sum_congr rfl fun j hj => ho i j hi hj)]
    simp [ha,hb]
  rw [he'] at hcut
  omega

omit h in
theorem reserve_one (r : V) (hd : ∀ v, v ≠ r → ∃ e, a e = v) :
    ∃ R : E → Bool, (∀ v, v ≠ r → Covered a b R v) ∧
      ∑ e, price R e ≤ 2 * ((Fintype.card E : ℝ) + Fintype.card V - 1) := by
  classical
  let P := {v // v ≠ r}
  let pick := fun v : P => (hd _ v.property).choose
  let A := univ.image pick
  let R := fun e => decide (e ∈ A)
  refine ⟨R,?_,?_⟩
  · intro v hv
    let u : P := ⟨v,hv⟩
    exact Or.inl ⟨pick u,mem_filter.mpr ⟨mem_univ _,(hd _ hv).choose_spec⟩,
      decide_eq_true (mem_image.mpr ⟨u,mem_univ _,rfl⟩)⟩
  · have hl : A.card + 1 ≤ Fintype.card V := by
      have hx : A.card ≤ Fintype.card P := card_image_le.trans (by rw [card_univ])
      have hp : Fintype.card P = Fintype.card V - 1 := by
        rw [show Fintype.card P = Fintype.card V - Fintype.card {u : V // u = r}
          from Fintype.card_subtype_compl (fun u => u = r)]
        simp
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    have hp (e : E) : price R e = 2 + (if e ∈ A then 1 else 0 : ℝ) * 2 := by
      by_cases h : e ∈ A <;> norm_num [price,R,h]
    simp only [hp,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
    have eq : ∑ e, (if e ∈ A then 1 else 0 : ℝ) = A.card := by simp
    rw [eq]
    linarith [show (A.card : ℝ) + 1 ≤ Fintype.card V by exact_mod_cast hl]

theorem sparsity (hn : 2 ≤ Fintype.card V) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 2 * (length m + Fintype.card V - 1) := by
  obtain ⟨E,inst,a,b,r,f,he,ha,hd,hdown⟩ := label h hn
  obtain ⟨R,hcov,hp⟩ := reserve_one (a:=a) (b:=b) r hdown
  obtain ⟨t,ht,hc⟩ := round a b (bridgeless h he) ha r f hd R hcov
  have hm : length m = Fintype.card E := by rw [he,matrix_length];simp
  exact ⟨t,ht,by rw [hm];exact hc.trans hp⟩

theorem bound (hn : 4 ≤ Fintype.card V) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (length m - 1) := by
  by_cases hs : (Fintype.card V : ℝ) + 1 ≤ length m
  · obtain ⟨t,ht,hc⟩ := sparsity h (by omega)
    exact ⟨t,ht,by linarith⟩
  have ht : ∀ i, deg m i = 2 := by
    intro i
    by_contra hne
    have hlt : ∑ _ : V, (2:ℕ) < ∑ i, deg m i :=
      sum_lt_sum (fun j _ => lower h (by omega) j)
        ⟨i,mem_univ _,lt_of_le_of_ne (lower h (by omega) i) (Ne.symm hne)⟩
    obtain ⟨E,inst,a,b,r,f,he,_⟩ := label h (by omega)
    have hv : length m = Fintype.card E := by rw [he,matrix_length];simp
    have htot : ∑ i, deg m i = 2 * Fintype.card E := by
      unfold length at hv
      exact_mod_cast (show ((∑ i, deg m i : ℕ) : ℝ) = 2 * Fintype.card E by linarith)
    rw [sum_const,card_univ,smul_eq_mul,htot] at hlt
    rw [hv] at hs
    norm_cast at hs
    omega
  refine ⟨m,⟨sym h,supp h,fun i => by rw [ht];exact even_two,
    fun A ha han => lt_of_lt_of_le (by decide) (cuts h A ha han)⟩,?_⟩
  have hm := h.card_le (by omega)
  rw [cost_rel] at hm
  linarith [show (4:ℝ) ≤ Fintype.card V by exact_mod_cast hn]

end Integer

def IntegerOpt (G : SimpleGraph V) : Prop :=
  ∃ m, Feasible G (rel m) ∧ length m = LP G

theorem integer_floor (hn : 4 ≤ Fintype.card V) (h : IntegerOpt G) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) := by
  obtain ⟨m,hm,he⟩ := h
  obtain ⟨t,ht,hcost⟩ := Integer.bound hm hn
  rw [he] at hcost
  exact ht.tsp_le.trans (ht.le_floor (by linarith))

theorem Theta.integer (n : ℕ) : IntegerOpt (Theta.graph n) := by
  classical
  let m := fun i j => if (Theta.graph n).Adj i j then (1:ℕ) else 0
  have he : rel m = Theta.unit n := by
    funext i j
    by_cases h : (Theta.graph n).Adj i j
    · have ha : Theta.Adj i j := h
      simp [m,h,rel,Theta.unit,ha]
    · rw [Theta.unit_supp i j h]
      simp [m,h,rel]
  refine ⟨m,he.symm ▸ Theta.unit_feasible n,?_⟩
  rw [← cost_rel,he]
  obtain ⟨y,hy,heq⟩ := LP_attained ⟨_,Theta.unit_feasible n⟩
  exact le_antisymm (heq ▸ (Theta.exact_values n).2.2.2.2.1 y hy) (Theta.unit_feasible n).LP_le

theorem integer_ratio : integralityRatio IntegerOpt = 4 / 3 := by
  apply integralityRatio_eq
  · rintro W _ _ H x hn hx ⟨m,hm,he⟩
    obtain ⟨t,ht,hc⟩ := Integer.bound hm hn
    exact ⟨t,ht,by linarith [hx.LP_le]⟩
  · intro r hr
    by_contra! h
    have hd : 0 < 4 - 3*r := by linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (2 / (4 - 3*r))
    have hlarge := (div_lt_iff₀ hd).mp hn
    have hc : 4 ≤ Fintype.card (Theta.V n) := by simp [Theta.V];omega
    obtain ⟨t,ht,hcost⟩ := hr _ _ hc (Theta.unit_feasible n) (Theta.integer n)
    rw [Theta.cost_unit] at hcost
    nlinarith [Theta.length_ge ht]

end Gap
