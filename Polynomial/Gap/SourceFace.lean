import Gap.SourceMobile
import Gap.SourceSharedWiring

/-! The common exterior is the original contracted labelled graph.
Its attachments remember the physical contacts, independent of the
orientation chosen by rank. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
    (X : Wiring M G) {k : Member M} {x y : V}

abbrev firstEnd := startF (Ear.host M G) X.labels
abbrev lastEnd := stopF (Ear.host M G) X.labels

def face (k : Member M) : Exterior (Member M) ↥(fiber k) ↥X.labels where
  a := X.firstEnd
  b := X.lastEnd
  z := k
  site := fun d => if ha : X.start d ∈ fiber k then ⟨X.start d,ha⟩ else
      if hb : X.stop d ∈ fiber k then ⟨X.stop d,hb⟩ else
        ⟨(onto M k).choose,mem_fiber.mpr (onto M k).choose_spec⟩
  loopless := fun e => Contraction.loopless e.val
  safe := X.solid

omit [DecidableEq V] in
lemma part_step (d : ↥X.labels) :
    (X.firstEnd d = part M (X.start d) ∧ X.lastEnd d = part M (X.stop d)) ∨
    (X.lastEnd d = part M (X.start d) ∧ X.firstEnd d = part M (X.stop d)) := by
  have he := X.directed d
  unfold Ends.joins at he
  change ((_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _)) at he
  unfold firstEnd lastEnd startF stopF
  tauto

omit [DecidableEq V] in
lemma step_inc (d : ↥X.labels) :
    d ∈ inc X.firstEnd X.lastEnd k ↔ part M (X.start d) = k ∨ part M (X.stop d) = k := by
  rw [inc,mem_filter]
  have := X.part_step d
  simp only [mem_univ,true_and]
  grind

lemma face_step (d : ↥X.labels) (hd : d ∈ inc X.firstEnd X.lastEnd k) :
    ((X.face k).site d).val = X.start d ∧ X.start d ∈ fiber k ∨
    ((X.face k).site d).val = X.stop d ∧ X.stop d ∈ fiber k := by
  rcases (X.step_inc d).mp hd with h|h
  · exact .inl ⟨by simp [face,mem_fiber,h],mem_fiber.mpr h⟩
  have hn : part M (X.start d) ≠ k := fun hh => X.unequal d (hh.trans h.symm)
  exact .inr ⟨by simp [face,mem_fiber,h,hn],mem_fiber.mpr h⟩

lemma face_touch {e : X.Wire} (hx : x ∈ fiber k) (hy : y ∉ fiber k)
    (he : Touch X.a X.b x e y) :
    ∃ d : ↥X.labels, e = .inr d ∧ (X.face k).site d = ⟨x,hx⟩ ∧
      Touch X.firstEnd X.lastEnd k d (part M y) := by
  cases e with
  | inl e =>
    have hh : part M (X.a (.inl e)) = part M (X.b (.inl e)) := (internal.mp e.property.1).2
    rw [mem_fiber] at hx hy
    unfold Touch at he
    grind
  | inr d =>
    have hh := X.part_step d
    change (X.start d = x ∧ X.stop d = y) ∨ (X.stop d = x ∧ X.start d = y) at he
    refine ⟨d,rfl,?_,?_⟩
    · apply Subtype.ext
      rw [mem_fiber] at hx hy
      rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
      · simp [face,ha,hx]
      simp [face,hb,ha,hx,hy]
    unfold Touch
    rw [mem_fiber] at hx
    grind

omit [DecidableEq V] in
lemma away_along (h : Shell.Along X.a X.b (fiber k) x y) : X.Away k (part M x) (part M y) := by
  intro S hs
  let T := univ.filter fun v => part M v ∈ S
  have ht (v) : v ∈ T ↔ part M v ∈ S := by simp [T]
  rw [← ht,← ht]
  apply h
  intro e ha hb
  rw [ht,ht]
  cases e with
  | inl e => rw [show part M (X.a (.inl e)) = part M (X.b (.inl e)) from (internal.mp e.property.1).2]
  | inr d =>
    have hh := X.part_step d
    change part M (X.start d) ∈ S ↔ part M (X.stop d) ∈ S
    change X.start d ∉ fiber k at ha
    change X.stop d ∉ fiber k at hb
    rw [mem_fiber] at ha hb
    have hi : X.firstEnd d ≠ k := by grind
    have hj : X.lastEnd d ≠ k := by grind
    have hz : X.firstEnd d ∈ S ↔ X.lastEnd d ∈ S := hs d hi hj
    grind

lemma face_active (hx : x ∈ fiber k) (h : X.Active k x) : (X.face k).Effective ⟨x,hx⟩ := by
  obtain ⟨e,d,u,v,he,hd,ht,hu,ho⟩ := h
  have hi := of_decide_eq_true he
  have hn := of_decide_eq_false hd
  simp only [insideAt,Missing.inner,inc,mem_filter,mem_univ,true_and] at hi hn
  have hu' : u ∈ fiber k := by unfold Touch at ht; grind
  have hv : v ∉ fiber k := by unfold Touch at hu; grind
  obtain ⟨f,w,z,hw,hwn,hz,hf,hr⟩ := Shell.return_site hu' hv ho
  obtain ⟨d',_,hd',ht'⟩ := X.face_touch hx hv hu
  obtain ⟨f',_,hf',hu'⟩ := X.face_touch hw hz hf
  exact ⟨d',f',_,_,hd',fun hh => hwn (congrArg Subtype.val (hf'.symm.trans hh)),
    ht',hu',X.away_along hr⟩

lemma face_exit {e : X.Wire} (he : e ∈ X.outs k) :
    ∃ d : ↥X.labels, e = .inr d ∧
      Exit (X.face k) ⟨X.a e,(mem_filter.mp he).2.1⟩ d ∧
      Touch X.firstEnd X.lastEnd k d (part M (X.b e)) := by
  obtain ⟨d,hd,hv,ht⟩ := X.face_touch (e:=e) (mem_filter.mp he).2.1
    (mem_filter.mp he).2.2 (.inl ⟨rfl,rfl⟩)
  exact ⟨d,hd,⟨mem_filter.mpr ⟨mem_univ _,ht.imp And.left And.left⟩,hv⟩,ht⟩

end Gap.Ear.Wiring
