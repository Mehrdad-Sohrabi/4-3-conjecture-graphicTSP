import Gap.SourceResidual

/-!
# Exterior labels at sites hidden by the replacement

For a site with no exterior route to any other site the selected
load is always even. This follows by summing the exterior parities
over the components meeting that site outside the auxiliary vertex.
-/
noncomputable section
namespace Gap.Source.Exterior
open Finset Labelled Circle.Stem
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {p c a x r : V} {Y : Finset V}
    {L : Exterior X V D} {B : D → Bool}

omit [Fintype V] in
theorem even_load (hi : ¬ L.Effective r) (hb : ∀ x, Even (chosen L.a L.b B x)) :
    Even (L.load B r) := by
  let P := fun i => ∃ e u, L.site e = r ∧ Touch L.a L.b L.z e u ∧
    Outside L.a L.b L.z u i
  let S := univ.filter fun i => i ≠ L.z ∧ P i
  have mem (i) : i ∈ S ↔ i ≠ L.z ∧ P i := by simp [S]
  have hz : L.z ∉ S := by simp [mem]
  have touch (e : D) (u) (ht : Touch L.a L.b L.z e u) : u ∈ S ↔ L.site e = r := by
    constructor
    · intro hu
      obtain ⟨_,d,v,hd,hv,ho⟩ := (mem _).mp hu
      by_contra hn
      exact hi ⟨d,e,v,u,hd,hn,hv,ht,ho⟩
    intro he
    have hu : u ≠ L.z := by
      have := L.loopless e
      unfold Touch at ht
      grind
    exact (mem _).mpr ⟨hu,e,u,he,ht,fun _ _ => Iff.rfl⟩
  have same (e : D) (ha : L.a e ≠ L.z) (hb : L.b e ≠ L.z) :
      L.a e ∈ S ↔ L.b e ∈ S := by
    rw [mem,mem,and_iff_right ha,and_iff_right hb]
    exact ⟨fun ⟨d,u,hd,hu,ho⟩ => ⟨d,u,hd,hu,fun R hR => (ho R hR).trans (hR e ha hb)⟩,
      fun ⟨d,u,hd,hu,ho⟩ => ⟨d,u,hd,hu,fun R hR => (ho R hR).trans (hR e ha hb).symm⟩⟩
  let w (e : D) (i : X) := if B e = true ∧ i ∈ S then 1 else (0 : ℕ)
  have sum (i : X) (hi : i ∈ S) : chosen L.a L.b B i =
      ∑ e, ((if L.a e = i then w e i else 0) + (if L.b e = i then w e i else 0)) := by
    rw [chosen,card_filter,inc,sum_filter]
    apply sum_congr rfl
    intro e _
    have := L.loopless e
    simp only [w,hi,and_true]
    split_ifs <;> grind
  have at_end (e : D) (i : X) : ∑ j ∈ S, (if i = j then w e j else 0) = w e i := by
    by_cases hi : i ∈ S <;> simp [w,hi]
  let extra (e : D) := if L.a e ∈ S ∧ L.b e ∈ S ∧ B e then 1 else (0 : ℕ)
  have count (e : D) : w e (L.a e) + w e (L.b e) =
      (if L.a e = L.z ∨ L.b e = L.z then if L.site e = r ∧ B e then 1 else 0 else 0) +
      (extra e + extra e) := by
    by_cases ha : L.a e = L.z
    · have ht := touch e (L.b e) (.inl ⟨ha,rfl⟩)
      simp only [w,extra,ha,hz,ht]
      split_ifs <;> grind
    by_cases hbe : L.b e = L.z
    · have ht := touch e (L.a e) (.inr ⟨hbe,rfl⟩)
      simp only [w,extra,hbe,hz,ht]
      split_ifs <;> grind
    simp only [w,extra,ha,hbe,same e ha hbe]
    split_ifs <;> grind
  have h : Even (∑ i ∈ S, chosen L.a L.b B i) := even_sum _ (fun i _ => hb i)
  rw [sum_congr rfl sum,sum_comm] at h
  have eq (e) : (∑ i ∈ S, ((if L.a e = i then w e i else 0) +
      (if L.b e = i then w e i else 0))) = w e (L.a e) + w e (L.b e) := by
    rw [sum_add_distrib,at_end,at_end]
  simp_rw [eq,count] at h
  rw [sum_add_distrib,sum_add_distrib,Nat.even_add] at h
  rw [load,card_filter,inc,sum_filter]
  exact h.mpr ⟨_,rfl⟩

/-- Move the inactive incidences to the shared terminal. -/
def shrink (L : Exterior X V D) {S : Finset V} (p : ↥S) : Exterior X ↥S D where
  a := L.a
  b := L.b
  z := L.z
  site d := if h : L.site d ∈ S then ⟨L.site d,h⟩ else p
  loopless := L.loopless
  safe := L.safe

variable {S : Finset V} {q v : ↥S}

omit [Fintype V] [Fintype X] [Fintype D] in
theorem keep_effective (h : L.Linked q.val v.val) (hn : q ≠ v) :
    (L.shrink q).Effective q := by
  obtain ⟨e,d,i,j,he,hd,hi,hj,ho⟩ := h
  exact ⟨e,d,i,j,by simp [shrink,he],by simp [shrink,hd,hn.symm],hi,hj,ho⟩

theorem shrink_parity (hi : ∀ i ∉ S, ¬ L.Effective i)
    (hb : ∀ x, Even (chosen L.a L.b B x)) (q v : ↥S) :
    Even ((L.shrink q).load B v) ↔ Even (L.load B v.val) := by
  have he (d) : (L.shrink q).site d = v ↔
      L.site d = v.val ∨ (L.site d ∉ S ∧ q = v) := by
    simp only [shrink]
    split
    · rename_i h
      simp only [h,not_true_eq_false,false_and,or_false]
      exact Subtype.ext_iff
    rename_i h
    have hn : L.site d ≠ v.val := fun eq => h (eq.symm ▸ v.property)
    simp [h,hn]
  by_cases hq : q = v
  · subst q
    let T := (inc L.a L.b L.z).filter fun d => L.site d ∉ S ∧ B d
    have ht : T.card = ∑ i ∈ Sᶜ, L.load B i := by
      have eq (i : V) (hi : i ∈ Sᶜ) : L.load B i = (T.filter fun d => L.site d = i).card := by
        unfold load T
        congr 1
        ext d
        have := mem_compl.mp hi
        simp only [mem_filter]
        grind
      rw [sum_congr rfl eq]
      exact (card_eq_sum_card_fiberwise (t:=Sᶜ) (f:=L.site)
        (fun d hd => mem_compl.mpr (mem_filter.mp hd).2.1))
    have ht' : Even T.card := by
      rw [ht]
      exact even_sum _ fun i hi' => even_load (hi i (mem_compl.mp hi')) hb
    have eq : (L.shrink v).load B v = L.load B v.val + T.card := by
      rw [load,load,card_filter,card_filter,show T =
        (inc L.a L.b L.z).filter (fun d => L.site d ∉ S ∧ B d) from rfl,card_filter,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      have := he d
      have := v.property
      change (if (L.shrink v).site d = v ∧ B d then 1 else (0 : ℕ)) = _
      split_ifs <;> grind
    rw [eq,Nat.even_add]
    tauto
  have eq : (L.shrink q).load B v = L.load B v.val := by
    unfold load
    congr 1
    ext d
    simp only [mem_filter,he,hq,and_false,or_false]
    rfl
  rw [eq]

end Gap.Source.Exterior
