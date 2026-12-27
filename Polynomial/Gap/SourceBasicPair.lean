import Gap.SourceOuter

/-! A basic order on the contracted graph retaining the dummy bit
and the single-use marginal on every physical edge. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Terminal Replacement
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
    {G : SimpleGraph V} {p x : V}

structure Pattern (G : SimpleGraph V) (p x : V) (b : Bool) (m : V → V → ℕ)
    : Prop extends Physical G m where
  odd : ∀ i, Odd (deg m i) ↔ b = true ∧ (i = p ∨ i = x)

theorem Pattern.states {m : V → V → ℕ} {b : Bool} (h : Pattern G p x b m) :
    (b = false → Tour G m) ∧ (b = true → OpenTour G p x m) := by
  constructor
  · intro he
    exact ⟨h.symm,h.supp,fun i => by rw [← Nat.not_odd_iff_even,h.odd,he];simp,h.conn⟩
  intro he
  exact ⟨h.symm,h.supp,fun i => by rw [h.odd,he];simp,h.conn⟩

theorem Pattern.of_states {m : V → V → ℕ} {b : Bool} (h : (b = false → Tour G m) ∧
    (b = true → OpenTour G p x m)) : Pattern G p x b m := by
  cases b
  · have ht := h.1 rfl
    exact ⟨⟨ht.symm,ht.supp,ht.conn⟩,fun i => by
      simp [Nat.not_odd_iff_even.mpr (ht.even i)]⟩
  have ht := h.2 rfl
  exact ⟨⟨ht.symm,ht.supp,ht.conn⟩,fun i => by simp [ht.odd i]⟩

def BasicPair (G : SimpleGraph V) (p x : V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (b : I → Bool) (m : I → V → V → ℕ),
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    (∑ i, if b i then w i else 0) = 2/3 ∧ (∀ i, Pattern G p x (b i) (m i)) ∧
    (∀ u v, G.Adj u v → (∑ i, if Odd (m i u v) then w i else 0) = 2/3) ∧
    ∑ i, w i * (3 * length (m i)) ≤ 4 * ((Fintype.card V : ℝ) - 1)

theorem trim (w : I → ℝ) (b : I → Bool) (m : I → V → V → ℕ)
    (hw : ∀ i, 0 ≤ w i) (ht : (∑ i, w i) = 1)
    (hb : (∑ i, if b i then w i else 0) = 2/3) (hm : ∀ i, Pattern G p x (b i) (m i))
    (ho : ∀ u v, G.Adj u v → (∑ i, if Odd (m i u v) then w i else 0) = 2/3)
    (hc : ∑ i, w i * (3 * length (m i)) ≤ 4 * ((Fintype.card V : ℝ) - 1)) :
    BasicPair G p x := by
  let A := univ.filter (fun i => 0 < w i)
  have retained (f : I → ℝ) (hf : ∀ i, w i = 0 → f i = 0) :
      (∑ i : ↥A, f i.val) = ∑ i, f i := by
    have h := sum_attach A f
    rw [attach_eq_univ] at h
    rw [h]
    apply sum_filter_of_ne
    intro i _ he
    exact lt_of_le_of_ne (hw i) (Ne.symm (mt (hf i) he))
  refine ⟨↥A,inferInstance,fun i => w i.val,fun i => b i.val,fun i => m i.val,
    fun i => (mem_filter.mp i.property).2,(retained w (fun _ h => h)).trans ht,
    (retained (fun i => if b i then w i else 0) (by intros; simp_all only [ite_self])).trans hb,
    fun i => hm _,?_,?_⟩
  · exact fun u v he => (retained (fun i => if Odd (m i u v) then w i else 0)
      (fun i hi => by simp [hi])).trans (ho u v he)
  exact le_trans (retained (fun i => w i * (3 * length (m i))) (fun i hi => by simp [hi])).le hc

theorem basic_pair (hg : TwoConnected G) (hsub : Subcubic G) (hne : p ≠ x)
    (h₂ : (neigh G p).card = 2) : BasicPair G p x := by
  have hn : 3 ≤ Fintype.card V := by
    have := card_lt_univ_of_notMem (s := neigh G p) (x := p) (by simp)
    omega
  obtain ⟨f,hf,hd,hu⟩ := Terminal.st hg hne (card_pos.mp (by omega))
  obtain ⟨E,inst,A,B,adj,hb,lt,hle,down,up,hinj,_⟩ := Slice.edge_order hg hn hf hd
  have h : Plan G p x A B f := by
    refine ⟨hne,adj,hb,lt,(hle p).trans h₂.le,fun i => (hle i).trans (hsub i),down,?_⟩
    intro i hi hi'
    obtain ⟨j,hj,hij⟩ := hu i hi hi'
    obtain ⟨e,he,_⟩ := up _ _ hj hij
    exact ⟨e,he⟩
  have hl (e) : aug A x e ≠ aug B p e := by
    cases e with
    | none => exact hne.symm
    | some e => exact (adj e).ne
  obtain ⟨R,hpR,hcov⟩ := reserves A B p x h.loopless f lt h.source
    (fun i _ => h.degrees i) down h.up
  obtain ⟨I,inst,w,C,hw,h₁,hC,hm⟩ := parity (aug A x) (aug B p) hl
    (noBridge_add A B p x hb f lt down)
  let D := fun i e => C i (some e)
  let m := fun i => matrix A B (copies R (D i))
  refine trim w (fun i => C i none) m hw h₁ (hm none)
    (fun i => Pattern.of_states (Terminal.realize A B p x adj f lt R hcov _ (hC i))) ?_ ?_
  · intro u v he
    obtain ⟨e,he⟩ : ∃ e, (A e = u ∧ B e = v) ∨ (A e = v ∧ B e = u) := by
      rcases lt_or_gt_of_ne (hf.ne he.ne) with hj|hj
      · obtain ⟨e,hb,ha⟩ := up u v he hj
        exact ⟨e,.inr ⟨ha,hb⟩⟩
      obtain ⟨e,hb,ha⟩ := up v u he.symm hj
      exact ⟨e,.inl ⟨ha,hb⟩⟩
    refine Eq.trans ?_ (hm (some e))
    apply sum_congr rfl
    intro i _
    have hh : m i u v = copies R (D i) e := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h.single hinj _ _
      exact (matrix_symm _ _ _ _ _).trans (h.single hinj _ _)
    rw [hh]
    cases he' : C i (some e) <;> cases hr : R e <;> norm_num [copies,D,he',hr]
  simp only [m,matrix_length,mul_sum]
  rw [sum_comm]
  exact le_trans (le_of_eq (sum_congr rfl fun e _ =>
    mean_price w D h₁ (fun q => hm (some q)) R e)) hpR

end Gap.Source
