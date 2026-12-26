import Gap.Round

/-! # The all-plain tree case of Section 13

Each non-leaf other than the root is split into its outgoing and incoming
sides. Tree edges, links and length-zero stems have distinct labels. The
proper-descendant requirement ensures that the stem itself is not a bridge.
-/
noncomputable section
open Finset
open scoped Classical
namespace Gap

def Child {V : Type} (p : V → V) (v : V) := ∃ w, w ≠ v ∧ p w = v
def Below {V : Type} (p : V → V) (v w : V) := ∃ k : ℕ, p^[k] w = v

variable {V : Type} {G : SimpleGraph V}

structure Plain (G : SimpleGraph V) where
  r : V
  p : V → V
  L : Finset (V × V)
  f : V → ℕ
  root : p r = r
  tree : ∀ v, v ≠ r → G.Adj v (p v)
  links : ∀ e ∈ L, G.Adj e.1 e.2
  down : ∀ v, v ≠ r → f (p v) < f v
  jump : ∀ e ∈ L, f e.2 < f e.1
  unique : ∀ e ∈ L, ∀ d ∈ L, e.1 = d.1 → e = d
  cross : ∀ v, v ≠ r → ∃ u w, Below p v u ∧ ¬ Below p v w ∧
    (Child p v → u ≠ v) ∧ ((u,w) ∈ L ∨ (w,u) ∈ L)

namespace Plain
variable (T : Plain G)
def split (v : V) := v ≠ T.r ∧ Child T.p v
def out (v : V) : V × Bool := (v,false)
def pin (v : V) : V × Bool := (v,decide (T.split v))
abbrev P := {v : V // v ≠ T.r}
abbrev S := {v : V // T.split v}
abbrev E := T.P ⊕ ↥T.L ⊕ T.S

def a : T.E → V × Bool
  | .inl v => out v.val
  | .inr (.inl e) => out e.val.1
  | .inr (.inr v) => out v.val
def b : T.E → V × Bool
  | .inl v => T.pin (T.p v.val)
  | .inr (.inl e) => T.pin e.val.2
  | .inr (.inr v) => T.pin v.val

@[simp] theorem pin_ne {v : V} : T.pin v ≠ out v ↔ T.split v := by
  simp [pin,out]
theorem loopless : ∀ e, T.a e ≠ T.b e := by
  rintro (v|e|v)
  · exact fun h => (T.tree _ v.property).ne (congrArg Prod.fst h)
  · exact fun h => (T.links _ e.property).ne (congrArg Prod.fst h)
  · exact (T.pin_ne.mpr v.property).symm

theorem root_min (v : V) : T.f T.r ≤ T.f v := by
  by_cases h : v = T.r
  · rw [h]
  exact (root_min (T.p v)).trans (T.down v h).le
termination_by T.f v
decreasing_by exact T.down v h

theorem link_tail (e : ↥T.L) : e.val.1 ≠ T.r := by
  intro h
  have := T.jump _ e.property
  rw [h] at this
  exact this.not_ge (T.root_min _)

theorem below_le {v w : V} (h : Below T.p v w) : T.f v ≤ T.f w := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T.p^[k] w = T.r
    · rw [h,T.root]; exact T.root_min _
    exact (T.down _ h).le.trans ih

theorem below_next {v w : V} (h : Below T.p v w) (hw : w ≠ v) : Below T.p v (T.p w) := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => exact (hw hk).elim
  | succ k => exact ⟨k,by rw [← Function.iterate_succ_apply,hk]⟩

section
variable (Q : V × Bool → Prop) (v : V)
  (tree : ∀ w, w ≠ T.r → w ≠ v → (Q (out w) ↔ Q (T.pin (T.p w))))
  (stem : ∀ w, w ≠ v → (Q (out w) ↔ Q (T.pin w)))

include tree stem in
theorem exterior (w : V) (hw : ¬ Below T.p v w) : Q (out w) ↔ Q (out T.r) := by
  by_cases h : w = T.r
  · rw [h]
  have hne : w ≠ v := fun he => hw ⟨0,he⟩
  have hn : ¬ Below T.p v (T.p w) := by
    rintro ⟨k,hk⟩
    exact hw ⟨k+1,by rw [Function.iterate_succ_apply,hk]⟩
  exact (tree w h hne).trans ((stem _ (fun he => hn ⟨0,he⟩)).symm.trans
    (exterior _ hn))
termination_by T.f w
decreasing_by exact T.down w h

include tree stem in
theorem interior (w : V) (hw : Below T.p v w) (hne : w ≠ v) :
    Q (out w) ↔ Q (T.pin v) := by
  have hr : w ≠ T.r := by
    intro heq; subst w
    obtain ⟨k,hk⟩ := hw
    exact hne ((Function.iterate_fixed T.root k).symm.trans hk)
  rw [tree w hr hne]
  by_cases hp : T.p w = v
  · rw [hp]
  exact (stem _ hp).symm.trans (interior _ (T.below_next hw hne) hp)
termination_by T.f w
decreasing_by exact T.down w hr
end

theorem bypass (Q : V × Bool → Prop) (v : V) (hv : v ≠ T.r)
    (tree : ∀ w, w ≠ T.r → w ≠ v → (Q (out w) ↔ Q (T.pin (T.p w))))
    (stem : ∀ w, w ≠ v → (Q (out w) ↔ Q (T.pin w)))
    (links : ∀ e ∈ T.L, Q (out e.1) ↔ Q (T.pin e.2)) :
    Q (T.pin v) ↔ Q (T.pin (T.p v)) := by
  obtain ⟨u,w,hu,hw,hne,hL⟩ := T.cross v hv
  have wp : ¬ Below T.p v (T.p v) := fun h => (T.down v hv).not_ge (T.below_le h)
  have we : w ≠ v := fun e => hw ⟨0,e⟩
  have hi : (Q (out u) ↔ Q (T.pin v)) ∧ (Q (T.pin u) ↔ Q (T.pin v)) := by
    by_cases h : u = v
    · subst u
      have he : T.pin v = out v := by
        by_contra h
        exact hne (T.pin_ne.mp h).2 rfl
      rw [he]; simp
    have h' := T.interior Q v tree stem u hu h
    exact ⟨h',(stem u h).symm.trans h'⟩
  have hl : Q (T.pin v) ↔ Q (out w) := by
    rcases hL with h|h
    · exact hi.1.symm.trans ((links _ h).trans (stem _ we).symm)
    · exact ((links _ h).trans hi.2).symm
  exact hl.trans ((T.exterior Q v tree stem w hw).trans
    ((T.exterior Q v tree stem _ wp).symm.trans (stem _ (T.tree _ hv).ne.symm)))

theorem close_stem (Q : V × Bool → Prop) (w : V)
    (h : ∀ hw : T.split w, Q (T.a (.inr (.inr ⟨w,hw⟩))) ↔ Q (T.b (.inr (.inr ⟨w,hw⟩)))) :
    Q (out w) ↔ Q (T.pin w) := by
  by_cases hw : T.pin w = out w
  · rw [hw]
  exact h (T.pin_ne.mp hw)

theorem close_tree (Q : V × Bool → Prop)
    (tree : ∀ w, w ≠ T.r → (Q (out w) ↔ Q (T.pin (T.p w))))
    (stem : ∀ w, Q (out w) ↔ Q (T.pin w)) (w : V) :
    Q (out w) ↔ Q (out T.r) := by
  by_cases hw : w = T.r
  · rw [hw]
  exact (tree w hw).trans ((stem _).symm.trans (close_tree Q tree stem _))
termination_by T.f w
decreasing_by exact T.down w hw

theorem bridgeless : Labelled.noBridge T.a T.b := by
  intro A e ha hb
  let Q := fun u => u ∈ A
  by_contra! h
  have same (d : T.E) (hd : d ≠ e) : Q (T.a d) ↔ Q (T.b d) := by
    have := h d hd
    unfold Q
    tauto
  suffices Q (T.a e) ↔ Q (T.b e) from hb (this.mp ha)
  rcases e with v|e|v
  · have hs (w : V) : Q (out w) ↔ Q (T.pin w) :=
      T.close_stem Q w fun _ => same _ (by simp)
    exact (hs _).trans (T.bypass Q _ v.property
      (fun w hw hn => same (.inl ⟨w,hw⟩) (by simp [Subtype.ext_iff, hn])) (fun w _ => hs w)
      (fun d hd => same (.inr (.inl ⟨d,hd⟩)) (by simp)))
  · have hs (w : V) : Q (out w) ↔ Q (T.pin w) :=
      T.close_stem Q w fun _ => same _ (by simp)
    have ht := T.close_tree Q (fun w hw => same (.inl ⟨w,hw⟩) (by simp)) hs
    exact (ht _).trans ((ht _).symm.trans (hs _))
  · have ht (w : V) (hw : w ≠ T.r) := same (.inl ⟨w,hw⟩) (by simp)
    exact (ht _ v.property.1).trans (T.bypass Q _ v.property.1 (fun w hw _ => ht w hw)
      (fun w hn => T.close_stem Q w fun _ => same _ (by simp [Subtype.ext_iff, hn]))
      (fun d hd => same (.inr (.inl ⟨d,hd⟩)) (by simp))).symm

end Plain
end Gap
