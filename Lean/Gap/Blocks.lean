import Gap.Connectivity
import Gap.Cap

/-!
# Reduction to the 2-vertex-connected case

Split the graph at a separating vertex into two induced subgraphs. The
restriction of a feasible point is feasible on either side and costs add.
Tours on the two sides concatenate by addition of their multiplicities.
The induction keeps two units of saving in the inequality scaled by three
for orders two and three, and four units from order four on.
-/

noncomputable section
namespace Gap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x : V → V → ℝ}

namespace Blocks

private theorem outside {S : Finset V} (h : S ≠ univ) : ∃ j, j ∉ S := by
  by_contra! h'
  exact h (eq_univ_of_forall h')

private theorem small_complete (hn : Fintype.card V = 2 ∨ Fintype.card V = 3)
    (hG : TwoConnected G) (hx : Feasible G x) : ∀ i j : V, i ≠ j → G.Adj i j := by
  intro i j hij
  rcases hn with hn | hn
  · have hall : ({i, j} : Finset V) = univ :=
      (card_eq_iff_eq_univ _).mp (by rw [card_pair hij, hn])
    have hdeg := hx.two_le_deg hn.ge i
    by_contra h
    unfold deg at hdeg
    rw [← hall, sum_insert (by simpa using hij), sum_singleton,
      hx.supp i i (by simp), hx.supp i j h] at hdeg
    norm_num at hdeg
  · obtain ⟨k, hki, hkj⟩ := third_vertex hn.ge hij
    have hall : ({i, j, k} : Finset V) = univ := by
      apply (card_eq_iff_eq_univ _).mp
      rw [card_insert_of_notMem (by simp [hij, hki.symm]), card_pair hkj.symm, hn]
    obtain ⟨a, ha, b, hb, hbk, hab⟩ := hG k {i} (by simp [hki])
      (singleton_nonempty i) ⟨j, by simp [hij.symm], hkj.symm⟩
    have ha' := mem_singleton.mp ha
    have hb' : b = j := by
      have hbi := mt mem_singleton.mpr hb
      have : b ∈ ({i, j, k} : Finset V) := hall ▸ mem_univ b
      simpa [hbi, hbk] using this
    exact ha' ▸ hb' ▸ hab

/-- The only blocks of orders two and three have tours of length two and three. -/
private theorem small (hn : Fintype.card V = 2 ∨ Fintype.card V = 3)
    (hG : TwoConnected G) (hx : Feasible G x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 := by
  let m : ℕ := if Fintype.card V = 2 then 2 else 1
  let t : V → V → ℕ := fun i j => if j = i then 0 else m
  have hm : 0 < m := by unfold m; split <;> decide
  have hdeg (i : V) : deg t i = 2 := by
    unfold deg
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hs : (∑ j ∈ univ.erase i, t i j) = ∑ _j ∈ univ.erase i, m := by
      apply sum_congr rfl
      intro j hj
      exact ite_eq_right (mem_erase.mp hj).1
    rw [hs, sum_const, card_erase_of_mem (mem_univ _), card_univ]
    rcases hn with h | h <;> simp [t, m, h]
  refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    simp [t, eq_comm]
  · intro i j h
    have he : i = j := by
      by_contra hij
      exact h (small_complete hn hG hx i j hij)
    simp [t, he]
  · intro i
    rw [hdeg]
    exact even_two
  · intro S hne hp
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hj⟩ := outside hp
    have hji : j ≠ i := by rintro rfl; contradiction
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨i, hi, sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j, mem_compl.mpr hj, by simpa [t, hji] using hm⟩⟩
  · have hlen : length t = (Fintype.card V : ℝ) := by
      simp [length, hdeg]
    have hn' : 2 ≤ (Fintype.card V : ℝ) := by exact_mod_cast (show 2 ≤ Fintype.card V by omega)
    linarith [hx.card_le (by omega)]

/-! ## Restriction to a vertex subset and extension by zero -/

variable {A B : Finset V} {R : Type} [AddCommMonoid R]

def part (G : SimpleGraph V) (A : Finset V) : SimpleGraph ↥A where
  Adj i j := G.Adj i.val j.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ => by simp⟩

private def restrictTo (A : Finset V) (x : V → V → R) : ↥A → ↥A → R :=
  fun i j => x i.val j.val

def extend (f : ↥A → ↥A → R) (i j : V) :=
  if hi : i ∈ A then if hj : j ∈ A then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

def shore (A S : Finset V) : Finset ↥A := univ.filter fun i : ↥A => i.val ∈ S

omit [Fintype V] in
@[simp] theorem mem_shore {S : Finset V} {i : ↥A} :
    i ∈ shore A S ↔ i.val ∈ S := by simp [shore]

omit [Fintype V] [DecidableEq V] in
theorem sum_carry (s : Finset V) (t : Finset ↥A) (g : V → R) (f : ↥A → R)
    (hm : ∀ i : ↥A, i ∈ t ↔ i.val ∈ s)
    (hz : ∀ i, i ∉ A → g i = 0)
    (he : ∀ i : ↥A, g i.val = f i) : ∑ i ∈ s, g i = ∑ i ∈ t, f i := by
  let e : ↥A ↪ V := Function.Embedding.subtype (fun i => i ∈ A)
  calc
    _ = ∑ i ∈ t.map e, g i := by
      symm
      apply sum_subset
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        exact (hm j).mp hj
      · intro i hi hnot
        apply hz i
        intro hiA
        exact hnot (mem_map.mpr ⟨⟨i, hiA⟩, (hm _).mpr hi, rfl⟩)
    _ = _ := sum_subtype_map_embedding (fun i _ => he i)

theorem deg_extend (f : ↥A → ↥A → R) (i : V) :
    deg (extend f) i = if hi : i ∈ A then deg f ⟨i, hi⟩ else 0 := by
  by_cases hi : i ∈ A
  · rw [dite_eq_left hi]
    apply sum_carry _ _ _ _ (by simp)
    · intro j hj; simp [extend, hj]
    · intro j; simp [extend, hi]
  · simp [deg, extend, hi]

theorem total_extend (f : ↥A → ↥A → R) :
    (∑ i, deg (extend f) i) = ∑ i, deg f i := by
  apply sum_carry _ _ _ _ (by simp)
  · intro i hi; simp [deg_extend, hi]
  · intro i; simp [deg_extend]

theorem cut_extend (f : ↥A → ↥A → R) (S : Finset V) :
    cut (extend f) S = cut f (shore A S) := by
  unfold cut
  apply sum_carry _ _ _ _ (by simp)
  · intro i hi; simp [extend, hi]
  · intro i
    apply sum_carry _ _ _ _ (by simp)
    · intro j hj; simp [extend, hj]
    · intro j; simp [extend]

private theorem cut_add (f g : V → V → R) (S : Finset V) :
    cut (f + g) S = cut f S + cut g S := by
  simp [cut, sum_add_distrib]

private theorem cost_split (a : ↥A → ↥A → ℝ) (b : ↥B → ↥B → ℝ) :
    cost (extend a + extend b) = cost a + cost b := by
  have hd (i : V) : deg (extend a + extend b) i = deg (extend a) i + deg (extend b) i :=
    by simp [deg, sum_add_distrib]
  rw [cost, cost, cost]
  simp only [hd, sum_add_distrib, total_extend, add_div]

private theorem length_split (a : ↥A → ↥A → ℕ) (b : ↥B → ↥B → ℕ) :
    length (extend a + extend b) = length a + length b := by
  have hd (i : V) : deg (extend a + extend b) i = deg (extend a) i + deg (extend b) i :=
    by simp [deg, sum_add_distrib]
  rw [length, length, length]
  simp only [hd, sum_add_distrib, total_extend, Nat.cast_add, add_div]

/-! ## Splitting through a common vertex -/

variable {r : V}

/-- The other side of the split lies on the same side of each extended cut
as the shared vertex. -/
private theorem feasible_part (hx : Feasible G x)
    (hr : r ∈ A) (hcommon : ∀ i, i ∈ A → i ∈ B → i = r)
    (hsplit : x = extend (restrictTo A x) + extend (restrictTo B x)) :
    Feasible (part G A) (restrictTo A x) := by
  refine ⟨fun i j => hx.symm _ _, fun i j => hx.nonneg _ _,
    fun i j h => hx.supp _ _ h, ?_⟩
  intro S hne hp
  let U := univ.filter fun i : V => if hi : i ∈ A then (⟨i, hi⟩ : ↥A) ∈ S else
    (⟨r, hr⟩ : ↥A) ∈ S
  have hU (i : ↥A) : i.val ∈ U ↔ i ∈ S := by simp [U]
  have ha : shore A U = S := by ext i; rw [mem_shore, hU]
  have hb (i : ↥B) : i ∈ shore B U ↔ (⟨r, hr⟩ : ↥A) ∈ S := by
    rw [mem_shore]
    by_cases hi : i.val ∈ A
    · rw [hcommon i.val hi i.property]
      exact hU ⟨r, hr⟩
    · simp [U, hi]
  have hzero : cut (restrictTo B x) (shore B U) = 0 := by
    by_cases h : (⟨r, hr⟩ : ↥A) ∈ S
    · have ht : shore B U = univ := eq_univ_of_forall fun i => (hb i).mpr h
      rw [ht, cut, Finset.compl_univ]; simp
    · have ht : shore B U = ∅ := by ext i; simp [hb, h]
      simp [ht, cut]
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj⟩ := outside hp
  have h := hx.cuts U ⟨i.val, (hU i).mpr hi⟩ (by
    intro he
    exact hj ((hU j).mp (by rw [he]; exact mem_univ _)))
  rw [hsplit, cut_add, cut_extend, cut_extend, ha, hzero, add_zero] at h
  exact h

omit [Fintype V] in
private theorem extend_symm {t : ↥A → ↥A → ℕ} (ht : Tour (part G A) t) (i j : V) :
    extend t i j = extend t j i := by
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [extend, hi, hj]
  exact ht.symm _ _

omit [Fintype V] in
private theorem extend_supp {t : ↥A → ↥A → ℕ} (ht : Tour (part G A) t)
    (i j : V) (h : ¬ G.Adj i j) : extend t i j = 0 := by
  unfold extend
  split
  · split
    · exact ht.supp _ _ h
    · rfl
  · rfl

private theorem extend_even {t : ↥A → ↥A → ℕ} (ht : Tour (part G A) t) (i : V) :
    Even (deg (extend t) i) := by
  rw [deg_extend]
  split
  · exact ht.even _
  · exact Even.zero

omit [Fintype V] in
private theorem shore_pos {t : ↥A → ↥A → ℕ} (ht : Tour (part G A) t)
    {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∉ S) (hia : i ∈ A) (hja : j ∈ A) :
    0 < cut t (shore A S) := by
  apply ht.conn _ ⟨⟨i, hia⟩, mem_shore.mpr hi⟩
  intro he
  have : (⟨j, hja⟩ : ↥A) ∈ shore A S := by rw [he]; exact mem_univ _
  exact hj (mem_shore.mp this)

/-- Addition of the two multiplicity matrices glues the block tours. -/
private theorem assemble {a : ↥A → ↥A → ℕ} {b : ↥B → ↥B → ℕ} (hra : r ∈ A)
    (hrb : r ∈ B) (hall : ∀ i, i ∈ A ∨ i ∈ B)
    (ha : Tour (part G A) a) (hb : Tour (part G B) b) :
    Tour G (extend a + extend b) := by
  constructor
  · intro i j
    simp only [Pi.add_apply, extend_symm ha i j, extend_symm hb i j]
  · intro i j hij
    simp only [Pi.add_apply, extend_supp ha i j hij, extend_supp hb i j hij, add_zero]
  · intro i
    have hd : deg (extend a + extend b) i = deg (extend a) i + deg (extend b) i :=
      by simp [deg, sum_add_distrib]
    rw [hd]
    exact (extend_even ha i).add (extend_even hb i)
  · intro S hne hp
    rw [cut_add, cut_extend, cut_extend]
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hj⟩ := outside hp
    by_cases hr : r ∈ S
    · rcases hall j with hja | hjb
      · exact add_pos_of_pos_of_nonneg (shore_pos ha hr hj hra hja) (Nat.zero_le _)
      · exact add_pos_of_nonneg_of_pos (Nat.zero_le _) (shore_pos hb hr hj hrb hjb)
    · rcases hall i with hia | hib
      · exact add_pos_of_pos_of_nonneg (shore_pos ha hi hr hia hra) (Nat.zero_le _)
      · exact add_pos_of_nonneg_of_pos (Nat.zero_le _) (shore_pos hb hi hr hib hrb)

private theorem split_point (hx : Feasible G x) {S : Finset V} (hr : r ∉ S)
    (hc : ∀ a ∈ S, ∀ b ∉ S, b ≠ r → ¬ G.Adj a b) :
    x = extend (restrictTo (insert r S) x) + extend (restrictTo Sᶜ x) := by
  funext i j
  have hd : x r r = 0 := hx.supp _ _ (by simp)
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp [extend, restrictTo, hi, hj]
    · by_cases hjr : j = r
      · simp [extend, restrictTo, hi, hjr]
      · simp [extend, hi, hj, hjr, hx.supp i j (hc i hi j hj hjr)]
  · by_cases hj : j ∈ S
    · by_cases hir : i = r
      · simp [extend, restrictTo, hir, hj, hr]
      · have hz := hx.supp i j (fun h => hc j hj i hi hir h.symm)
        simp [extend, hi, hj, hir, hz]
    · by_cases hir : i = r
      · by_cases hjr : j = r
        · simp [hir, hjr, extend, restrictTo, hr, hd]
        · simp [hir, hjr, extend, restrictTo, hr, hj]
      · simp [extend, restrictTo, hi, hj, hir]

/-! ## Strong induction over the number of vertices -/

theorem split_bound (hg : ¬ TwoConnected G) (hx : Feasible G x) (saving : ℝ)
    (ih : ∀ (A : Finset V), 2 ≤ Fintype.card ↥A → Fintype.card ↥A < Fintype.card V →
      ∀ {y}, Feasible (part G A) y →
        ∃ t, Tour (part G A) t ∧ 3 * length t ≤ 4 * cost y - saving) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 * saving := by
    unfold TwoConnected at hg
    push Not at hg
    obtain ⟨r, S, hr, ⟨p, hp⟩, ⟨q, hq, hqr⟩, hsep⟩ := hg
    let A := insert r S
    let B := Sᶜ
    have hra : r ∈ A := mem_insert_self _ _
    have hrb : r ∈ B := mem_compl.mpr hr
    have hpa : p ∈ A := mem_insert_of_mem hp
    have hqb : q ∈ B := mem_compl.mpr hq
    have hA : 2 ≤ Fintype.card ↥A := by
      rw [Fintype.card_coe]
      exact one_lt_card.mpr ⟨p, hpa, r, hra, by rintro rfl; contradiction⟩
    have hB : 2 ≤ Fintype.card ↥B := by
      rw [Fintype.card_coe]
      exact one_lt_card.mpr ⟨q, hqb, r, hrb, hqr⟩
    have hAl : Fintype.card ↥A < Fintype.card V := by
      rw [Fintype.card_coe]
      exact card_lt_univ_of_notMem (x := q) (by simp [A, hq, hqr])
    have hBl : Fintype.card ↥B < Fintype.card V := by
      rw [Fintype.card_coe]
      exact card_lt_univ_of_notMem (x := p) (by simp [B, hp])
    have hall : ∀ i, i ∈ A ∨ i ∈ B := by
      intro i
      by_cases hh : i ∈ S <;> simp [A, B, hh]
    have hcommon : ∀ i, i ∈ A → i ∈ B → i = r := by
      intro i hi hj
      exact (mem_insert.mp hi).resolve_right (mem_compl.mp hj)
    have hsplit : x = extend (restrictTo A x) + extend (restrictTo B x) :=
      split_point hx hr hsep
    have hsplit' : x = extend (restrictTo B x) + extend (restrictTo A x) :=
      hsplit.trans (add_comm _ _)
    have hfa := feasible_part hx hra hcommon hsplit
    have hfb := feasible_part hx hrb (fun i hi hj => hcommon i hj hi) hsplit'
    obtain ⟨a,ha,hac⟩ := ih A hA hAl hfa
    obtain ⟨b,hb,hbc⟩ := ih B hB hBl hfb
    refine ⟨_, assemble hra hrb hall ha hb, ?_⟩
    have hcost : cost x = cost (restrictTo A x) + cost (restrictTo B x) :=
      (congrArg cost hsplit).trans (cost_split _ _)
    rw [length_split]
    linarith

/-- A hereditary class can be checked block by block. In scaled units,
saving two in each block saves at least four if a cut vertex is present. -/
theorem orders_with_saving (saving : ℝ) (h0 : 0 ≤ saving) (h2 : saving ≤ 2)
    (P : ∀ {W : Type} [Fintype W] [DecidableEq W], SimpleGraph W → Prop)
    (hered : ∀ {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W},
      P H → ∀ A : Finset W, P (part H A))
    (h : ∀ {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {y : W → W → ℝ},
      4 ≤ Fintype.card W → TwoConnected H → Feasible H y → P H →
        ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y - saving)
    (n : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ},
      Fintype.card V = n → 2 ≤ n → Feasible G x → P G →
        ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - saving ∧
          (¬ TwoConnected G → 3 * length t ≤ 4 * cost x - 2 * saving) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G x hv hn hx hP
    by_cases hg : TwoConnected G
    · have hex : ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - saving := by
        by_cases h4 : 4 ≤ n
        · exact h (by omega) hg hx hP
        · obtain ⟨t,ht,hc⟩ := small (by omega) hg hx
          exact ⟨t,ht,by linarith⟩
      obtain ⟨t, ht, hc⟩ := hex
      exact ⟨t, ht, hc, fun hh => absurd hg hh⟩
    obtain ⟨t,ht,hc⟩ := split_bound hg hx saving (by
      intro A hA hAl y hy
      obtain ⟨u,hu,hl,_⟩ := ih _ (hAl.trans_eq hv) rfl hA hy (hered hP A)
      exact ⟨u,hu,hl⟩)
    exact ⟨t,ht,by linarith,fun _ => hc⟩

theorem all_orders
    (P : ∀ {W : Type} [Fintype W] [DecidableEq W], SimpleGraph W → Prop)
    (hered : ∀ {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W},
      P H → ∀ A : Finset W, P (part H A))
    (h : ∀ {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {y : W → W → ℝ},
      4 ≤ Fintype.card W → TwoConnected H → Feasible H y → P H →
        ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y - 2)
    (n : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ},
      Fintype.card V = n → 2 ≤ n → Feasible G x → P G →
        ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 ∧
          (¬ TwoConnected G → 3 * length t ≤ 4 * cost x - 4) :=
  by
    intro V _ _ G x hV hn hx hP
    simpa only [show (2:ℝ) * 2 = 4 by norm_num] using
      orders_with_saving 2 (by norm_num) le_rfl P hered h n hV hn hx hP

end Blocks

/-- Every feasible instance reduces to the capped, 2-vertex-connected case. -/
theorem of_blockBound (h : BlockBound) (hn : 4 ≤ Fintype.card V) (hx : Feasible G x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (cost x - 1) := by
  have main {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {y : W → W → ℝ}
      (hn' : 4 ≤ Fintype.card W) (hg : TwoConnected H) (hy : Feasible H y) :
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * (cost y - 1) := by
    obtain ⟨z, hz, hcap, hcost⟩ := cap_feasible (hg.bridgeless (by omega)) hy
    obtain ⟨t, ht, hb⟩ := h H z hn' hg hz hcap
    exact ⟨t, ht, by linarith⟩
  by_cases hg : TwoConnected G
  · exact main hn hg hx
  have weak {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {y : W → W → ℝ}
      (hn' : 4 ≤ Fintype.card W) (hg' : TwoConnected H) (hy : Feasible H y) (_ : True) :
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y - 2 := by
    obtain ⟨t, ht, hb⟩ := main hn' hg' hy
    exact ⟨t, ht, by linarith⟩
  obtain ⟨t, ht, _, hc⟩ := Blocks.all_orders (fun _ => True) (fun _ _ => trivial)
    weak _ rfl (by omega) hx trivial
  exact ⟨t, ht, by linarith [hc hg]⟩

end Gap
