import Gap.EarTotal

/-! # Root and one-exit arms of the ear system -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Missing Accounts Contraction Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (X : Wiring C.packing G) (k : C.Piece)

abbrev J := internals X.a X.b (fiber k)

lemma internal_step {T : Finset V} (hs : T ⊆ fiber k)
    (ht : T.Nonempty) (hn : T ≠ fiber k) :
    ∃ i ∈ T, ∃ j ∉ T, (Contraction.core C.packing).Adj i j := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,hv,hv'⟩ := exists_of_ssubset (show T ⊂ fiber k from ⟨hs,fun h => hn (Subset.antisymm hs h)⟩)
  have hr := Contraction.same.mp ((mem_fiber.mp (hs hu)).trans (mem_fiber.mp hv).symm)
  by_contra! h
  apply hv'
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  clear hv hv'
  induction hr with
  | refl => exact hu
  | tail _ he ih => exact by_contra fun hh => h _ ih _ hh he

variable {X k} {W : X.Wire → ℕ} {r B : X.Wire → Bool}

lemma toggle_connected (hw : Toggle (X.J k) B W)
    {m : X.Wire → ℕ} (hm : ∀ e ∈ X.J k, W e ≤ m e)
    {T : Finset V} (hs : T ⊆ fiber k) (ht : T.Nonempty) (hn : T ≠ fiber k) :
    ∃ i ∈ T, ∃ j ∉ T, 0 < matrix X.a X.b m i j ∧ j ∈ fiber k := by
  obtain ⟨i,hi,j,hj,hij⟩ := internal_step k hs ht hn
  obtain ⟨u,hu,v,hv,huv,hne⟩ := core_bridgeless _ T _ _ hi hj hij
  by_contra! h
  have unused (x y : V) (hx : x ∈ T) (hy : y ∉ T) (hxy : (Contraction.core C.packing).Adj x y) :
      ∃ d ∈ X.J k, W d = 0 ∧ ((X.a d = x ∧ X.b d = y) ∨
        (X.a d = y ∧ X.b d = x)) := by
    obtain ⟨d,hd⟩ := X.kept hxy
    change (X.a d = x ∧ X.b d = y) ∨ (X.a d = y ∧ X.b d = x) at hd
    have hx' := hs hx
    have hy' := mem_fiber.mpr ((internal.mp hxy).2.symm.trans (mem_fiber.mp hx'))
    have hjd : d ∈ X.J k := mem_filter.mpr ⟨mem_univ _,by grind⟩
    refine ⟨d,hjd,?_,hd⟩
    by_contra! hu
    have hh := matrix_uses X.a X.b m d (lt_of_lt_of_le (Nat.pos_of_ne_zero hu) (hm d hjd))
    rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ha,hb] at hh
      exact h x hx y hy hh hy'
    · rw [ha,hb,matrix_symm] at hh
      exact h x hx y hy hh hy'
  obtain ⟨e,he,he',heq⟩ := unused i j hi hj hij
  obtain ⟨d,hd,hd',hdq⟩ := unused u v hu hv huv
  have := hw.1 e he d hd he' hd'
  grind

lemma toggle_local {R : Finset V} (ho : X.Down k) (hw : Toggle (X.J k) B W) (hd : ∀ v ∈ fiber k, (X.insideAt k v).card = 2)
    (hr : Disjoint (fiber k) R → ∃ e ∈ X.outs k, 0 < copies r B e) :
    Local G X.a X.b (fiber k) (R) X.level B
      (matrix X.a X.b (cycleCount X.a X.b (fiber k) W r B)) := by
  let m := cycleCount X.a X.b (fiber k) W r B
  have hg := X.physical
  refine ⟨matrix_symm _ _ _,?_,cycle_parity (fun e => (hg e).ne) hd hw,?_⟩
  · intro i j hij
    apply sum_eq_zero
    intro e _
    have h₁ := hg e
    have h₂ := h₁.symm
    split_ifs <;> grind
  intro T hs ht hdis
  by_cases hn : T = fiber k
  · subst T
    obtain ⟨e,he,hr'⟩ := hr hdis
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    refine ⟨_,ha,_,hb,matrix_uses _ _ _ e ?_,.inr (ho e ha hb)⟩
    change 0 < m e
    unfold m cycleCount
    rw [ite_eq_left he]
    omega
  have hm : ∀ e ∈ X.J k, W e ≤ m e := by
    intro e he
    unfold m cycleCount
    rw [ite_eq_left he]
    omega
  obtain ⟨i,hi,j,hj,hij,hsj⟩ := toggle_connected hw hm hs ht hn
  exact ⟨i,hi,j,hj,hij,.inl hsj⟩

variable (X k)
lemma arm_cost (hk : C.Ordinary k) (ho : X.Down k) {R : Finset V}
    (hr : Disjoint (fiber k) R → (X.outs k).Nonempty) :
    GateCan G X.a X.b (fiber k) R X.level
      (4 * (((fiber k).card : ℝ) - 1) + 4 * (X.outs k).card) := by
  have hd := X.one hk
  have hc : (X.J k).card = (fiber k).card := internal_count (fun e => (X.physical e).ne) hd
  let r (_ : X.Wire) := true
  apply Can.gate
  refine ⟨fun _ => ∅,by simp [Legal],?_⟩
  intro I inst p B hw _
  obtain ⟨U,hu,hprice⟩ := cycle_bits (J:=X.J k) (by rw [hc];exact C.ordinary_size hk)
    p B hw.pos hw.prob (fun e he => hw.marginal e (mem_filter.mp he).2.1)
  have hu' (i : I) : Disjoint (fiber k) R → ∃ e ∈ X.outs k, 0 < copies r (B i) e := by
    intro h
    obtain ⟨e,he⟩ := hr h
    exact ⟨e,he,by cases h : B i e <;> simp [copies,r,h]⟩
  refine ⟨_,fun i => toggle_local ho (hu i) hd (hu' i),?_⟩
  rw [cycle_price hw U r]
  have he : ∑ e ∈ X.outs k, price r e = 4 * ((X.outs k).card : ℝ) := by
    simp [price,r,mul_comm]
  rw [he]
  rw [hc] at hprice
  exact add_le_add_left hprice _

theorem arm (hk : C.Ordinary k) (ho : X.Down k) (hc : (X.outs k).card = 1) :
    X.pay k (base k) := by
  apply (X.arm_cost k hk ho (R:=∅) (fun _ => card_pos.mp (by omega))).mono
  rw [hc,base,Nat.cast_one]
  linarith

theorem root (hk : C.Ordinary k) (he : X.outs k = ∅) (v : V) (hv : v ∈ fiber k) :
    X.RootRule k v := by
  have ho : X.Down k := by
    intro e ha hb
    have hh : e ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,ha,hb⟩
    rw [he] at hh
    contradiction
  apply (X.arm_cost k hk ho (R:={v}) (fun h => (disjoint_left.mp h hv (mem_singleton_self _)).elim)).mono
  rw [he,base,card_empty,Nat.cast_zero]
  linarith

end Gap.Ear.Wiring
