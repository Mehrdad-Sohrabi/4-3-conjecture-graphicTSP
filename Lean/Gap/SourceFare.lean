import Gap.SourceFace

/-! A fare is a local rounding rule on a given exterior law. Each
member supplies its own internal bits. They agree on all old labels
between members, and their union has even degree everywhere. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {M G : SimpleGraph V}
    (X : Wiring M G) {k : Member M} {v : V} {R : Finset V} {c : ℝ}

def Fare (k : Member M) (R : Finset V) (c : ℝ) : Demand ↥X.labels :=
  fun I _ w C => ∃ (B : I → X.Wire → Bool) (m : I → V → V → ℕ),
    (∀ i e, B i (.inr e) = C i e) ∧
    (∀ i v, v ∈ fiber k → Even (chosen X.a X.b (B i) v)) ∧
    (∀ i, Local G X.a X.b (fiber k) R X.level (B i) (m i)) ∧
    (∑ i, w i * (3 * length (m i))) ≤ c

def ReadyFare (k : Member M) (R : Finset V) (c : ℝ) :=
  Mobile X.firstEnd X.lastEnd k (Assessed X.firstEnd X.lastEnd (X.Fare k R c))

def unionBits (B : Member M → I → X.Wire → Bool) (i : I) (e : X.Wire) :=
  B (part M (X.a e)) i e

omit [Fintype I] [DecidableEq V] in
lemma union_equal {B : Member M → I → X.Wire → Bool} {C : I → ↥X.labels → Bool}
    (h : ∀ k i d, B k i (.inr d) = C i d) {e : X.Wire}
    (hv : v ∈ fiber k) (hi : X.a e = v ∨ X.b e = v) (i : I) :
    X.unionBits B i e = B k i e := by
  unfold unionBits
  cases e with
  | inr d => rw [h,h]
  | inl e =>
    have hh : part M (X.a (.inl e)) = part M (X.b (.inl e)) := (internal.mp e.property.1).2
    rw [mem_fiber] at hv
    rw [show part M (X.a (.inl e)) = k by grind]

omit [Fintype I] in
lemma union_even {B : Member M → I → X.Wire → Bool} {C : I → ↥X.labels → Bool}
    (h : ∀ k i d, B k i (.inr d) = C i d)
    (he : ∀ k i v, v ∈ fiber k → Even (chosen X.a X.b (B k i) v)) (i : I) (v : V) :
    Even (chosen X.a X.b (X.unionBits B i) v) := by
  have hv : v ∈ fiber (part M v) := mem_fiber.mpr rfl
  have eq : (inc X.a X.b v).filter (fun e => X.unionBits B i e) =
      (inc X.a X.b v).filter (fun e => B (part M v) i e) := by
    apply filter_congr
    intro e hm
    rw [X.union_equal h hv (mem_filter.mp hm).2 i]
  rw [chosen,eq]
  exact he _ i _ hv

omit [Fintype I] in
lemma union_local {B : Member M → I → X.Wire → Bool} {m : V → V → ℕ} {i : I}
    (h : Local G X.a X.b (fiber k) R X.level (B k i) m) :
    Local G X.a X.b (fiber k) R X.level (X.unionBits B i) m := by
  refine ⟨h.symm,h.host,?_,h.escape⟩
  intro v
  have eq : Accounts.bill X.a X.b (fiber k) (X.unionBits B i) v =
      Accounts.bill X.a X.b (fiber k) (B k i) v := by
    unfold Accounts.bill
    congr 1
    apply filter_congr
    intro e _
    simp only [unionBits,mem_fiber]
    grind
  rw [eq]
  exact h.parity _

theorem joint_fares {root : Member M → Finset V} {p : Member M → ℝ}
    (hr : ∀ k, root k ⊆ {v}) (h : ∀ k, X.ReadyFare k (root k) (p k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, p k := by
  have hl (e) : X.firstEnd e ≠ X.lastEnd e := Contraction.loopless e.val
  obtain ⟨J,f,w,C,hw,law,hc⟩ := Mobile.joint (T:=univ)
    (Q:=fun k => Assessed X.firstEnd X.lastEnd (X.Fare k (root k) (p k)))
    hl X.solid (fun k _ => h k)
  have hh (k) : X.Fare k (root k) (p k) J w C := hc k (mem_univ _) hw law
  unfold Fare at hh
  choose B m ha he hm hp using hh
  let N (i : J) (k : Member M) := m k i
  have hn : (univ : Finset J).Nonempty := by
    by_contra! hn
    have ht := law.prob
    simp [hn] at ht
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (Assembly.total (N i))) hn
  refine ⟨_,Accounts.combine (owner:=part M) (fun _ _ => mem_fiber) hr
    (fun k _ hx _ hy => X.level_eq k hx hy) (X.union_even ha he i) (N i)
    (fun k => X.union_local (hm k i)),?_⟩
  calc
    _ = (∑ j, w j) * (3 * length (Assembly.total (N i))) := by rw [law.prob,one_mul]
    _ ≤ ∑ j, w j * (3 * length (Assembly.total (N j))) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (law.pos j)
    _ = ∑ k, ∑ j, w j * (3 * length (N j k)) := by
      simp only [Assembly.sum_length,mul_sum]
      exact sum_comm
    _ ≤ _ := sum_le_sum fun k _ => hp k

end Gap.Ear.Wiring
