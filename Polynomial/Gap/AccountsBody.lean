import Gap.AccountsCycle

/-! # Paying for a degree-two member using the circle rule -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

abbrev J := internals (a H.links) (b H.links) (fiber k)

lemma internal_step {T : Finset V} (hs : T ⊆ fiber k)
    (ht : T.Nonempty) (hn : T ≠ fiber k) :
    ∃ i ∈ T, ∃ j ∉ T, (core C.packing).Adj i j := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,hv,hv'⟩ := exists_of_ssubset (show T ⊂ fiber k from ⟨hs,fun h => hn (Subset.antisymm hs h)⟩)
  have hr := same.mp ((mem_fiber.mp (hs hu)).trans (mem_fiber.mp hv).symm)
  by_contra! h
  apply hv'
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  clear hv hv'
  induction hr with
  | refl => exact hu
  | tail _ he ih => exact by_contra fun hh => h _ ih _ hh he

variable {H k} {W : Plan.Label H.links → ℕ} {r B : Plan.Label H.links → Bool}

lemma toggle_connected (hw : Toggle (H.J k) B W)
    {m : Plan.Label H.links → ℕ} (hm : ∀ e ∈ H.J k, W e ≤ m e)
    {T : Finset V} (hs : T ⊆ fiber k) (ht : T.Nonempty) (hn : T ≠ fiber k) :
    ∃ i ∈ T, ∃ j ∉ T, 0 < matrix (a H.links) (b H.links) m i j ∧ j ∈ fiber k := by
  obtain ⟨i,hi,j,hj,hij⟩ := internal_step k hs ht hn
  obtain ⟨u,hu,v,hv,huv,hne⟩ := core_bridgeless _ T _ _ hi hj hij
  by_contra! h
  have unused (x y : V) (hx : x ∈ T) (hy : y ∉ T) (hxy : (core C.packing).Adj x y) :
      ∃ d ∈ H.J k, W d = 0 ∧ ((a H.links d = x ∧ b H.links d = y) ∨
        (a H.links d = y ∧ b H.links d = x)) := by
    obtain ⟨d,hd⟩ := kept H.links hxy.1
    have hx' := hs hx
    have hy' := mem_fiber.mpr ((internal.mp hxy).2.symm.trans (mem_fiber.mp hx'))
    have hjd : d ∈ H.J k := mem_filter.mpr ⟨mem_univ _,by grind⟩
    refine ⟨d,hjd,?_,hd⟩
    by_contra! hu
    have hh := matrix_uses (a H.links) (b H.links) m d (lt_of_lt_of_le (Nat.pos_of_ne_zero hu) (hm d hjd))
    rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ha,hb] at hh
      exact h x hx y hy hh hy'
    · rw [ha,hb,matrix_symm] at hh
      exact h x hx y hy hh hy'
  obtain ⟨e,he,he',heq⟩ := unused i j hi hj hij
  obtain ⟨d,hd,hd',hdq⟩ := unused u v hu hv huv
  have := hw.1 e he d hd he' hd'
  grind

lemma toggle_local (hw : Toggle (H.J k) B W) (hd : ∀ v ∈ fiber k, (H.inn k v).card = 2)
    (hr : k ≠ H.plan.tree.root → ∃ e ∈ H.outs k, 0 < copies r B e) :
    Local G (a H.links) (b H.links) (fiber k) (H.roots k) H.level B
      (matrix (a H.links) (b H.links) (cycleCount (a H.links) (b H.links) (fiber k) W r B)) := by
  let m := cycleCount (a H.links) (b H.links) (fiber k) W r B
  have hg := Plan.host H.links C.packing_host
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
    have hn : k ≠ H.plan.tree.root := by
      intro h
      apply disjoint_left.mp hdis (mem_fiber.mpr (H.plan.lo k))
      simp [roots,h]
    obtain ⟨e,he,hr'⟩ := hr hn
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    refine ⟨_,ha,_,hb,matrix_uses _ _ _ e ?_,.inr (H.descend k e ha hb)⟩
    change 0 < m e
    unfold m cycleCount
    rw [ite_eq_left he]
    omega
  have hm : ∀ e ∈ H.J k, W e ≤ m e := by
    intro e he
    unfold m cycleCount
    rw [ite_eq_left he]
    omega
  obtain ⟨i,hi,j,hj,hij,hsj⟩ := toggle_connected hw hm hs ht hn
  exact ⟨i,hi,j,hj,hij,.inl hsj⟩

variable (H k)
lemma reserve :
    ∃ r : Plan.Label H.links → Bool,
      (k ≠ H.plan.tree.root → ∃ e ∈ H.outs k, r e = true) ∧
      ∑ e ∈ H.outs k, price r e =
        2 * ((H.outs k).card : ℝ) + (if k = H.plan.tree.root then 0 else 2) := by
  by_cases hk : k = H.plan.tree.root
  · have he : H.outs k = ∅ := (H.counts k).1.mpr hk
    exact ⟨fun _ => false,by simp [hk],by rw [he,ite_eq_left hk]; simp⟩
  obtain ⟨f,hf⟩ := ne_empty_iff_nonempty.mp (mt (H.counts k).1.mp hk)
  let r (e : Plan.Label H.links) := decide (e = f)
  refine ⟨r,fun _ => ⟨f,hf,by simp [r]⟩,?_⟩
  have eq (e : Plan.Label H.links) : price r e = 2 + if e = f then 2 else 0 := by
    by_cases he : e = f <;> norm_num [price,r,he]
  simp [eq,sum_add_distrib,hf,hk,mul_comm]

theorem cycle_fit (hd : ∀ v ∈ fiber k, (H.inn k v).card = 2)
    (hs : 4 ≤ (fiber k).card) :
    H.fits k (4 * (((fiber k).card : ℝ) - 1) +
      (2 * ((H.outs k).card : ℝ) + if k = H.plan.tree.root then 0 else 2)) := by
  have hc : (H.J k).card = (fiber k).card :=
    internal_count (fun e => (Plan.host H.links C.packing_host e).ne) hd
  obtain ⟨r,hr,hcost⟩ := H.reserve k
  refine ⟨fun _ => ∅,by simp [Legal],?_⟩
  intro I inst p B hw _
  obtain ⟨U,hu,hprice⟩ := cycle_bits (J:=H.J k) (by rw [hc]; exact hs) p B hw.pos hw.prob (fun e he => hw.marginal e (mem_filter.mp he).2.1)
  have hp (i : I) (hn : k ≠ H.plan.tree.root) : ∃ e ∈ H.outs k, 0 < copies r (B i) e := by
    obtain ⟨e,he,h⟩ := hr hn
    exact ⟨e,he,by cases hx : B i e <;> simp [copies,hx,h]⟩
  refine ⟨_,fun i => toggle_local (hu i) hd (hp i),?_⟩
  rw [cycle_price hw U r,hcost]
  rw [hc] at hprice
  exact add_le_add_left hprice _

lemma closed_two (hk : ¬ Contraction.Plain k) (hc : Slots.Closed C.m (fiber k))
    (v : V) (hv : v ∈ fiber k) : (H.inn k v).card = 2 := by
  have hne : ¬ C.Corner v := by
    intro h
    exact C.cycle_avoids_ring hc hv ⟨v,rfl,h⟩
  have h₀ : C.owner v = k := mem_fiber.mp hv
  have h := C.noncorner (i:=v) (h₀.symm ▸ hk) hne
  rw [H.inner_card k v hv,h.2,h.1]

lemma ordinary_fit (ho : C.Ordinary k) (hk : ¬Contraction.Plain k)
    (hl : (H.outs k).card ≤ 1 ∨ 1 ≤ C.allowance k) :
    H.fits k (C.credit H.plan.tree.root 4 k) := by
  have h := H.cycle_fit k (H.closed_two k hk ho.1) (C.ordinary_size ho)
  apply (show Can _ _ _ _ _ _ _ from h).mono
  unfold credit
  by_cases he : k = H.plan.tree.root
  · have hh : H.outs k = ∅ := (H.counts k).1.mpr he
    rw [hh,card_empty,Nat.cast_zero,ite_eq_left he,ite_eq_left he]
    linarith [Nat.cast_nonneg (α:=ℝ) (C.allowance k)]
  rw [ite_eq_right he,ite_eq_right he]
  have h₀ : (H.outs k).card ≤ C.allowance k + 1 := by
    have h₂ : (H.outs k).card ≤ 2 := (H.counts k).2
    omega
  have h₁ : ((H.outs k).card : ℝ) ≤ (C.allowance k : ℝ) + 1 := by exact_mod_cast h₀
  linarith

end
end Gap.Cover.Augmentation
