import Gap.EarPorts

/-! # Lifting the chosen path to original member labels

A course is a path in the split block with labels retained. The tail
of each arc belongs to the newly reached members. Its head is either
another such member or an actual vertex outside the branch.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K D H U : Finset V}
  {q : ↥D} {side : E → Bool} {F : Finset E}

def Same (L : Ends V E) (c : V → Prop) (e : E) := c (L.a e) ↔ c (L.b e)

omit [DecidableEq V] in
lemma same_iff {e : E} {u v : V} (h : L.joins e u v) (c : V → Prop) :
    Same L c e ↔ (c u ↔ c v) := by unfold Same; unfold Ends.joins at h; grind

/-- The two contacts on opposite sides can be connected inside the
    branch using just the chosen labels. -/
def RouteOut (L : Ends V E) (K : Finset V) (side : E → Bool) (F : Finset E) :=
  ∃ e ∈ F, ∃ d ∈ F, side e = true ∧ side d = false ∧
  ∃ i ∈ K, ∃ j ∈ K, ∃ u ∉ K, ∃ v ∉ K, L.joins e i u ∧ L.joins d j v ∧
  ∀ c : V → Prop, (∀ a ∈ F, L.a a ∈ K → L.b a ∈ K → Same L c a) → (c i ↔ c j)

/-- No label touches a still unreached member. -/
def Within (L : Ends V E) (K U : Finset V) (F : Finset E) :=
  ∀ e ∈ F, ∃ i ∈ U, ∃ j, (j ∈ U ∨ j ∉ K) ∧ L.joins e i j

/-- A cut certificate after deleting any one label, with the vertices
    outside the branch identified. -/
def Solid (L : Ends V E) (K U : Finset V) (F : Finset E) :=
  ∀ (c : V → Prop) (d : E), (∀ x ∉ K, ∀ y ∉ K, c x ↔ c y) →
    (∀ e ∈ F, e ≠ d → Same L c e) → ∀ x ∈ U, ∀ y ∉ K, c x ↔ c y

structure Course (L : Ends V E) (K D : Finset V) (side : E → Bool) (q : ↥D) where
  sub : D ⊆ K
  a : Live L K D
  b : Live L K D
  ne : a ≠ b
  p : List (Option (Option ↥D))
  r : List (Option (Option ↥D))
  turn : Turn (graph (split (core L K D) none (raiseSide L K D side))) (some none) none (some (some q))
    (far (core L K D) none (raiseSide L K D side) (some q) a)
    (far (core L K D) none (raiseSide L K D side) (some q) b) p r
  net : Network (core L K D) none (some q) (raiseSide L K D side) p r a b

namespace Course
variable (C : Course L K D side q)

abbrev Index := Arc C.p C.r
abbrev edge (i : C.Index) := (C.net.label i).val
abbrev start (i : C.Index) := fromV none (some q) C.p C.r i
abbrev stop (i : C.Index) := toV none (some q) C.p C.r i

lemma start_ne (i : C.Index) : C.start i ≠ none := by
  intro h
  have hl : level (some q) C.p C.r (C.stop i) < level (some q) C.p C.r (C.start i) := C.net.down i
  rw [h,C.net.root] at hl
  omega

lemma lifted (i : C.Index) :
    ∃ u v, L.joins (C.edge i) u v ∧ view D u = C.start i ∧ view D v = C.stop i := by
  rcases C.net.joins i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨_,_,.inl ⟨rfl,rfl⟩,h₁,h₂⟩
  exact ⟨_,_,.inr ⟨rfl,rfl⟩,h₂,h₁⟩

def tail (i : C.Index) := (C.lifted i).choose
def head (i : C.Index) := (C.lifted i).choose_spec.choose
lemma joins (i : C.Index) : L.joins (C.edge i) (C.tail i) (C.head i) :=
  (C.lifted i).choose_spec.choose_spec.1
lemma view_tail (i : C.Index) : view D (C.tail i) = C.start i :=
  (C.lifted i).choose_spec.choose_spec.2.1
lemma view_head (i : C.Index) : view D (C.head i) = C.stop i :=
  (C.lifted i).choose_spec.choose_spec.2.2

def used := univ.image C.tail
def labels := univ.image C.edge

lemma tail_mem (i : C.Index) : C.tail i ∈ C.used := mem_image_of_mem _ (mem_univ i)
lemma edge_mem (i : C.Index) : C.edge i ∈ C.labels := mem_image_of_mem _ (mem_univ i)
lemma used_sub : C.used ⊆ D := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  by_contra hn
  exact C.start_ne _ ((C.view_tail i).symm.trans (view_none.mpr hn))

lemma central (i : C.Index) : C.tail i = q.val ↔ C.net.label i = C.a ∨ C.net.label i = C.b := by
  rw [← view_some, C.view_tail]
  exact C.net.central _

lemma center : q.val ∈ C.used := by
  obtain ⟨i,hi⟩ := C.net.occurs.1
  rw [← (C.central _).mpr (.inl hi)]
  exact C.tail_mem _

lemma head_none (i : C.Index) : C.stop i = none ↔ C.head i ∉ K := by
  rw [← C.view_head,view_none]
  have hh : C.head i ∈ K → C.head i ∈ D := by
    have h : live L K D (C.edge i) := (C.net.label i).property
    have he := C.joins i
    unfold live at h
    unfold Ends.joins at he
    grind
  exact ⟨mt hh,mt (fun h => C.sub h)⟩

lemma head_used (i : C.Index) (hi : C.head i ∈ K) : C.head i ∈ C.used := by
  have hn : C.stop i ≠ none := fun hh => (C.head_none i).mp hh hi
  have hq : C.stop i ≠ some q := by
    intro hh
    have hl := C.net.down i
    have ht := C.turn
    have hh' : target (some (some q)) C.p C.r i = some (some q) := by
      change project none (target _ _ _ i) = some q at hh
      cases he : target (some (some q)) C.p C.r i <;> rw [he] at hh
      · contradiction
      exact congrArg some hh
    cases i with
    | inl j => exact ht.avoids₁ (hh' ▸ dst_mem _ _ j)
    | inr j => exact ht.avoids₂ (hh' ▸ dst_mem _ _ j)
  obtain ⟨j,hj,_⟩ := exits C.net C.turn i hn hq
  have hv := (C.view_tail j).trans (hj.trans (C.view_head i).symm)
  rw [view_mem (C.used_sub (C.tail_mem j))] at hv
  rw [view_some.mp hv.symm]
  exact C.tail_mem _

lemma within : Within L K C.used C.labels := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact ⟨_,C.tail_mem i,_,or_iff_not_imp_right.mpr fun hn => C.head_used i (not_not.mp hn),C.joins i⟩

lemma lift_contacts (c : V → Prop)
    (hc : ∀ i, C.head i ∈ K → (c (C.tail i) ↔ c (C.head i))) :
    ∀ i, c (C.tail i) ↔ c q.val := by
  let g (w : Option ↥D) := c (w.getD q).val
  have val (u) (hu : u ∈ C.used) : g (view D u) ↔ c u := by rw [view_mem (C.used_sub hu)];rfl
  have hh : ∀ i, g (C.start i) ↔ c q.val := by
    refine contacts_connected C.turn (g ∘ project none) ?_
    intro i h₁ h₂
    have hi : C.head i ∈ K := by
      by_contra hn
      have he := (C.head_none i).mpr hn
      change project none (target _ _ _ i) = none at he
      cases hh : target (some (some q)) C.p C.r i with
      | none => exact h₂ hh
      | some u =>
        rw [hh] at he
        exact h₁ (hh.trans (congrArg some he))
    change g (C.start i) ↔ g (C.stop i)
    rw [← C.view_tail,← C.view_head,val _ (C.tail_mem _),val _ (C.head_used _ hi)]
    exact hc _ hi
  exact fun i => (val _ (C.tail_mem i)).symm.trans (by rw [C.view_tail];exact hh i)

lemma route : RouteOut L K side C.labels := by
  obtain ⟨i,hi,hb⟩ := C.net.contacts true
  obtain ⟨j,hj,hc⟩ := C.net.contacts false
  have hk (i) := C.sub (C.used_sub (C.tail_mem i))
  refine ⟨_,C.edge_mem i,_,C.edge_mem j,hb,hc,_,hk i,_,hk j,_,(C.head_none i).mp hi,
    _,(C.head_none j).mp hj,C.joins i,C.joins j,?_⟩
  intro c hc
  have hh := C.lift_contacts c fun k hh => by
    refine (same_iff (C.joins k) _).mp (hc _ (C.edge_mem k) ?_ ?_) <;>
      have := hk k <;> have he := C.joins k <;> unfold Ends.joins at he <;> grind
  exact (hh i).trans (hh j).symm

end Course
end Gap.Ear
