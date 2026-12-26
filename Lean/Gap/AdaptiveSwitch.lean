import Gap.AdaptiveInk

/-! # Switching a deletion around the first site

Two colourings obtained by deleting opposite ring edges agree on the
other ring. On the first ring, the signs at every corner except the
site change. The signs on the arms therefore change precisely on the
interior of the complementary arc.
-/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j b c : V} {C : Finset V} {q : V → V} {f g : V → V → Bool}

def changed (q : V → V) (f g : V → V → Bool) := univ.filter fun i => f i (q i) ≠ g i (q i)

omit [DecidableEq V] in
@[simp] lemma changed_iff :
    i ∈ changed q f g ↔ f i (q i) ≠ g i (q i) := by simp [changed]

private lemma opposite {u v z w : Bool} (h : u ≠ v) (h' : z ≠ w) : (u = z ↔ v = w) := by
  cases u <;> cases v <;> cases z <;> cases w <;> simp_all

namespace TwoRings
variable (h : TwoRings G p a C F) (u : Pick F p x b) (he : F.Adj a y)
    (t : Tint G F C p a x y q f) (r : Tint G F C p a b y q g)

include t r in
lemma same_arm (hh : (G \ F).Adj i j) : i ∈ changed q f g ↔ j ∈ changed q f g := by
  have key (i j) (hh : (G \ F).Adj i j) : i ∈ changed q f g ↔ f i j ≠ g i j := by
    rw [changed_iff]
    by_cases hn : j = q i
    · rw [hn]
    exact not_congr (opposite (t.diff _ _ hh hn) (r.diff _ _ hh hn)).symm
  rw [key _ _ hh,key _ _ hh.symm]
  exact not_congr (opposite (t.reverse _ _ hh) (r.reverse _ _ hh))

include h u he t r

lemma signs (hr : F.Reachable p i) :
    ink q f x y i = ink q g b y i ↔ i = p := by
  have px := h.missing u.cut he t
  have pb := h.missing u.keep he r
  have nx := r.edge p x u.cut (fun hh => u.ne hh.2) (fun hh => u.keep.ne hh.1)
    (fun hh => h.distinct hh.1) (fun hh => h.rev.not_a he hh.1.symm)
  have nb := t.edge p b u.keep (fun hh => u.ne hh.2.symm) (fun hh => u.cut.ne hh.1)
    (fun hh => h.distinct hh.1) (fun hh => h.rev.not_a he hh.1.symm)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => simp [t.left,r.left]
  | @tail i j hi hij ih =>
    by_cases hj : j = p
    · simp [hj,t.left,r.left]
    apply iff_of_false _ hj
    by_cases hip : i = p
    · subst i
      rcases h.options u hij with hh|hh
      · rw [hh,← px,t.left,← r.left];exact nx
      rw [hh,← pb,r.left,← t.left];exact nb.symm
    have hri : F.Reachable p i := by rw [SimpleGraph.reachable_iff_reflTransGen];exact hi
    have hna : i ≠ a := fun e => h.apart (e ▸ hri)
    have hny : i ≠ y := fun e => h.apart ((e ▸ hri : F.Reachable p y).trans he.symm.reachable)
    have h₁ := t.edge i j hij (fun e => hip e.1) (fun e => hj e.2)
      (fun e => hna e.1) (fun e => hny e.1)
    have h₂ := r.edge i j hij (fun e => hip e.1) (fun e => hj e.2)
      (fun e => hna e.1) (fun e => hny e.1)
    exact mt ((opposite h₁ h₂).mpr) (mt ih.mp hip)

omit u he in
lemma fixed (hr : F.Reachable a i) :
    ink q f x y i = ink q g b y i := by
  have key (d : V → Bool) (hl : d a = false) (hu : ∀ i j, F.Adj i j → i ≠ p → j ≠ p →
      ¬(i = a ∧ j = y) → ¬(i = y ∧ j = a) → d i ≠ d j) : d y = false := by
    by_contra hn
    obtain ⟨w,n,ho,hh,hw⟩ := h.cycle h.ac
    refine odd_closed (a:=fun k => d (w k)) (by rw [hh]) ?_ ho
    intro k hk
    obtain ⟨hr,hr'⟩ := hw k hk
    have hip : w k ≠ p := fun e => h.rev.apart (e ▸ hr)
    have hjp : w (k+1) ≠ p := fun e => h.rev.apart (e ▸ hr.trans hr'.reachable)
    by_cases h₁ : w k = a ∧ w (k+1) = y
    · rw [h₁.1,h₁.2,hl];exact Ne.symm hn
    by_cases h₂ : w k = y ∧ w (k+1) = a
    · rw [h₂.1,h₂.2,hl];exact hn
    exact hu _ _ hr' hip hjp h₁ h₂
  have ty := key _ t.right (fun i j e hi hj => t.edge _ _ e (fun h => hi h.1) (fun h => hj h.2))
  have ry := key _ r.right (fun i j e hi hj => r.edge _ _ e (fun h => hi h.1) (fun h => hj h.2))
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rw [t.right,r.right]
  | @tail i j hi hij ih =>
    by_cases hj : j = a
    · rw [hj,t.right,r.right]
    by_cases hj' : j = y
    · rw [hj',ty,ry]
    have hri : F.Reachable a i := by rw [SimpleGraph.reachable_iff_reflTransGen];exact hi
    have hip : i ≠ p := fun e => h.rev.apart (e ▸ hri)
    have hjp : j ≠ p := fun e => h.rev.apart (e ▸ hri.trans hij.reachable)
    have h₁ := t.edge i j hij (fun e => hip e.1) (fun e => hjp e.2)
      (fun e => hj' e.2) (fun e => hj e.2)
    have h₂ := r.edge i j hij (fun e => hip e.1) (fun e => hjp e.2)
      (fun e => hj' e.2) (fun e => hj e.2)
    exact (opposite h₁ h₂).mp ih

lemma selected (hi : i ∈ C) :
    i ∈ changed q f g ↔ F.Reachable p i ∧ i ≠ p ∧ i ≠ x ∧ i ≠ b := by
  rw [changed_iff]
  rcases h.cover _ hi with hr|hr
  · have hh := h.signs u he t r hr
    have hn : i ≠ y := fun e => h.apart ((e ▸ hr : F.Reachable p y).trans he.symm.reachable)
    have hpx := u.cut.ne
    have hpb := u.keep.ne
    have hxb := u.ne
    unfold ink at hh
    simp only [hr,true_and]
    split_ifs at hh <;> cases e : f i (q i) <;> cases e' : g i (q i) <;>
      simp [e,e'] at hh <;> grind
  have hnp : ¬ F.Reachable p i := fun hri => h.apart (hri.trans hr.symm)
  have hnx : i ≠ x := fun e => hnp (e.symm ▸ u.cut.reachable)
  have hnb : i ≠ b := fun e => hnp (e.symm ▸ u.keep.reachable)
  have hh := h.fixed t r hr
  simp only [ink,hnx,hnb,false_or] at hh
  split at hh <;> simp_all

end TwoRings
end Gap.Adaptive
