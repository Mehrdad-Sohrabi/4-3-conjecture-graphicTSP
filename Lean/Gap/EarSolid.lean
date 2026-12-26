import Gap.EarCourse

/-! # Connectivity of an ear after deleting an arbitrary label -/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical

lemma pass {V E I : Type} [Fintype V] {a b : I → V} {e : I → E} (h : noBridge a b)
    (hi : Function.Injective e) (c : V → Prop) (d : E)
    (hc : ∀ i, e i ≠ d → (c (a i) ↔ c (b i))) :
    ∀ i, c (a i) ↔ c (b i) := by
  intro i
  by_cases hd : e i = d
  · subst d
    constructor
    · intro ha
      by_contra hb
      obtain ⟨j,hj,hj'⟩ := h (univ.filter c) i (by simp [ha]) (by simp [hb])
      simp [hc j (hi.ne hj)] at hj'
    intro hb
    by_contra ha
    obtain ⟨j,hj,hj'⟩ := h (univ.filter fun v => ¬ c v) i (by simp [ha]) (by simp [hb])
    simp [hc j (hi.ne hj)] at hj'
  exact hc _ hd

variable {V E : Type} [DecidableEq V] {L : Ends V E} {K D H U : Finset V}
  {q : ↥D} {side : E → Bool} {F : Finset E}

namespace Course
variable (C : Course L K D side q)

lemma edge_inj : Function.Injective C.edge := fun _ _ he => C.net.inj (Subtype.ext he)

def collapsed (c : V → Prop) (y : V) (w : Option ↥D) := c ((w.map Subtype.val).getD y)

lemma start_color (c : V → Prop) (y : V) (i : C.Index) :
    collapsed (D:=D) c y (C.start i) ↔ c (C.tail i) := by
  rw [← C.view_tail,view_mem (C.used_sub (C.tail_mem _))]
  rfl

lemma stop_color (c : V → Prop) (y : V) (hy : y ∉ K)
    (ho : ∀ x ∉ K, ∀ y ∉ K, c x ↔ c y) (i : C.Index) :
    collapsed (D:=D) c y (C.stop i) ↔ c (C.head i) := by
  by_cases hn : C.head i ∈ K
  · rw [← C.view_head,view_mem (C.used_sub (C.head_used _ hn))]
    rfl
  rw [(C.head_none _).mpr hn]
  exact ho _ hy _ hn

lemma solid : Solid L K C.used C.labels := by
  intro c d ho hc x hx y hy
  have he : ∀ i, c (C.tail i) ↔ c (C.head i) := by
    have hh := pass C.net.bridgeless C.edge_inj (collapsed c y) d fun i hi =>
      (C.start_color c y i).trans (((same_iff (C.joins i) _).mp
        (hc _ (C.edge_mem i) hi)).trans (C.stop_color c y hy ho i).symm)
    exact fun i => (C.start_color c y i).symm.trans ((hh i).trans (C.stop_color c y hy ho i))
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,_⟩ := C.net.contacts true
  have hh := C.lift_contacts c (fun i _ => he i)
  exact (hh i).trans ((hh j).symm.trans ((he j).trans (ho _ ((C.head_none _).mp hj) _ hy)))

/-- Both far ends of the outgoing edges reach the old network without
    using the center, a useful witness for testing effectiveness. -/
lemma outside (c : V → Prop) (y : V) (hy : y ∉ K)
    (ho : ∀ x ∉ K, ∀ y ∉ K, c x ↔ c y)
    (hc : ∀ i, C.tail i ≠ q.val → Same L c (C.edge i)) :
    ∀ i, c (C.head i) ↔ c y := by
  let g := collapsed (D:=D) c y
  have he : ∀ i, g (C.stop i) ↔ c y := by
    refine exits_connected C.turn (g ∘ project none) Iff.rfl ?_
    intro i hi
    have hn : C.tail i ≠ q.val := by
      intro hh
      have hs := (C.view_tail i).symm.trans ((view_some (q:=q)).mpr hh)
      change project none (source _ _ _ i) = some q at hs
      cases he : source (some (some q)) C.p C.r i <;> rw [he] at hs
      · contradiction
      exact hi (he.trans (congrArg some hs))
    exact (C.start_color _ _ i).trans (((same_iff (C.joins i) c).mp
      (hc i hn)).trans (C.stop_color _ _ hy ho i).symm)
  exact fun i => (C.stop_color _ _ hy ho i).symm.trans (he i)

end Course
end Gap.Ear
