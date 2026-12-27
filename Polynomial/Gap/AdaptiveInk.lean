import Gap.AdaptiveDarts

/-! # Signs on a ring after deleting one of its edges -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j b c : V} {C : Finset V} {q : V → V} {f : V → V → Bool}

def ink (q : V → V) (f : V → V → Bool) (x y i : V) :=
  if i = x ∨ i = y then !(f i (q i)) else f i (q i)

structure Tint (G F : SimpleGraph V) (C : Finset V) (p a x y : V)
    (q : V → V) (f : V → V → Bool) : Prop where
  left : ink q f x y p = true
  right : ink q f x y a = false
  edge : ∀ i j, F.Adj i j → ¬ (i = p ∧ j = x) → ¬ (i = x ∧ j = p) →
    ¬ (i = a ∧ j = y) → ¬ (i = y ∧ j = a) → ink q f x y i ≠ ink q f x y j
  reverse : ∀ i j, (G \ F).Adj i j → f i j ≠ f j i
  diff : ∀ i j, (G \ F).Adj i j → j ≠ q i → f i j ≠ f i (q i)

namespace TwoRings
variable (h : TwoRings G p a C F)
include h

lemma arms_degree (i) : (neigh (G \ F) i).card = if i ∈ C then 1 else 2 := by
  have he : neigh (G \ F) i = neigh G i \ neigh F i := by ext;simp
  have sub : neigh F i ⊆ neigh G i := fun _ he => mem_neigh.mpr (h.host (mem_neigh.mp he))
  rw [he,card_sdiff_of_subset sub]
  split
  · next hi => rw [h.all _ hi,h.two _ hi]
  next hi =>
    have ht : neigh F i = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ he => hi (h.red _ _ (mem_neigh.mp he))
    rw [ht,card_empty,Nat.sub_zero]
    exact (h.alternatives i).resolve_right (fun he => hi (h.cubic _ he))

lemma arms : ∃ q : V → V, ∀ i, (G \ F).Adj i (q i) := by
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (neigh (G \ F) i).card by
    rw [h.arms_degree i];split <;> decide)
  exact ⟨j,mem_neigh.mp hj⟩

lemma unique (hi : i ∈ C) (he : (G \ F).Adj i j) (he' : (G \ F).Adj i b) : j = b := by
  have hh := h.arms_degree i
  rw [ite_eq_left hi] at hh
  obtain ⟨v,hv⟩ := card_eq_one.mp hh
  have h₁ := mem_neigh.mpr he
  have h₂ := mem_neigh.mpr he'
  rw [hv,mem_singleton] at h₁ h₂
  exact h₁.trans h₂.symm

omit h in
lemma retain (t : Trim G H p a x y) (hx : F.Adj p x) (hy : F.Adj a y)
    (he : (G \ F).Adj i j) : H.Adj i j := by
  rw [t.edges]
  have hn : ¬ F.Adj i j := he.2
  have := hx.symm
  have := hy.symm
  exact ⟨he.1,by grind⟩

lemma core_iff (t : Trim G H p a x y) (hx : F.Adj p x) (hy : F.Adj a y) (i : V) :
    Core H p a i ↔ i ∈ C ∧ i ≠ x ∧ i ≠ y := by
  have hp := h.distinct
  have hpx := hx.ne
  have hay := hy.ne
  have hpy := (h.rev.not_a hy).symm
  have hax := (h.not_a hx).symm
  have hxy := h.diff hx hy
  have hd := t.scale {i}
  rw [Shore.singleton,Shore.singleton] at hd
  simp only [mem_singleton] at hd
  have hdeg := h.alternatives i
  have hh : i ∈ C ↔ (neigh G i).card = 3 := ⟨h.all i,h.cubic i⟩
  have hpc := h.pc
  have hac := h.ac
  rw [Core]
  split_ifs at hd <;> grind

lemma tint (hx : F.Adj p x) (hy : F.Adj a y) (hq : ∀ i, (G \ F).Adj i (q i))
    (hn : ¬ Strict G p a) : ∃ f, Tint G F C p a x y q f := by
  have hm := h.matched hn
  obtain ⟨H,t⟩ := h.trim hx hy (h.safe hm hx) (h.rev.safe hm.symm hy)
  obtain ⟨f,hf⟩ := Darts.get h.sub h.distinct t hn
  have hq' (i) := retain t hx hy (hq i)
  have edge (i j) (he : F.Adj i j) (hij : H.Adj i j) : ink q f x y i = f i j := by
    have ne : j ≠ q i := fun e => (hq i).2 (e ▸ he)
    have hh := hf.turn _ _ _ hij (hq' i) ne
    simp only [h.core_iff t hx hy,h.red i j he,true_and] at hh
    unfold ink
    split
    · next hj =>
        cases h₁ : f i (q i) <;> cases h₂ : f i j <;> simp_all
    next hj => exact ((hh.mpr (by tauto)).symm)
  refine ⟨f,?_,?_,?_,fun i j he => hf.rev _ _ (retain t hx hy he),?_⟩
  · simp [ink,hx.ne,(h.rev.not_a hy).symm,hf.first _ (hq' p)]
  · simp [ink,hy.ne,(h.not_a hx).symm,hf.last _ (hq' a)]
  · intro i j he h₁ h₂ h₃ h₄
    have hij := (t.edges _ _).mpr ⟨h.host he,h₁,h₂,h₃,h₄⟩
    rw [edge _ _ he hij,edge _ _ he.symm hij.symm]
    exact hf.rev _ _ hij
  intro i j he hne
  rw [Ne,hf.turn _ _ _ (retain t hx hy he) (hq' _) hne,h.core_iff t hx hy]
  exact fun hh => hne (h.unique hh.1 he (hq _))

lemma missing (_hx : F.Adj p x) (hy : F.Adj a y) (t : Tint G F C p a x y q f) :
    ink q f x y p = ink q f x y x := by
  by_contra hn
  obtain ⟨r,n,ho,he,hw⟩ := h.cycle h.pc
  refine odd_closed (a:=fun k => ink q f x y (r k)) (by rw [he]) ?_ ho
  intro k hk
  obtain ⟨hr,hk'⟩ := hw k hk
  have hna : r k ≠ a := fun e => h.apart (e ▸ hr)
  have hny : r k ≠ y := fun e => h.apart ((e ▸ hr : F.Reachable p y).trans hy.symm.reachable)
  by_cases h₁ : r k = p ∧ r (k+1) = x
  · rw [h₁.1,h₁.2];exact hn
  by_cases h₂ : r k = x ∧ r (k+1) = p
  · rw [h₂.1,h₂.2];exact Ne.symm hn
  exact t.edge _ _ hk' h₁ h₂ (fun e => hna e.1) (fun e => hny e.1)

end TwoRings
end Gap.Adaptive
