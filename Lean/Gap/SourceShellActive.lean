import Gap.SourceShell

/-! The existing physical gate test implies effectiveness after
contraction. The first return to the member supplies a distinct site. -/
noncomputable section
namespace Gap.Source.Shell
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {a b : E → V} {S : Finset V} {p q : ↥S} (h : Shell a b S)

def Along (a b : E → V) (S : Finset V) (x y : V) :=
  ∀ T : Finset V, (∀ e, a e ∉ S → b e ∉ S → (a e ∈ T ↔ b e ∈ T)) → (x ∈ T ↔ y ∈ T)

omit [Fintype E] [DecidableEq E] in
theorem return_site {x y v : V} (hx : x ∈ S) (hy : y ∉ S) (ho : Outside a b v x y) :
    ∃ d w z, w ∈ S ∧ w ≠ v ∧ z ∉ S ∧ Touch a b w d z ∧ Along a b S y z := by
  by_contra! hh
  let T := univ.filter fun u => u ∉ S ∧ Along a b S y u
  have ht (u) : u ∈ T ↔ u ∉ S ∧ Along a b S y u := by simp [T]
  have hy' : y ∈ T := (ht _).mpr ⟨hy,fun _ _ => Iff.rfl⟩
  apply (ht _).mp ((ho T ?_).mpr hy') |>.1
  · exact hx
  intro d had hbd
  rw [ht,ht]
  constructor
  · rintro ⟨ha,he⟩
    have hb : b d ∉ S := fun hb => hh d _ _ hb hbd ha (.inr ⟨rfl,rfl⟩) he
    exact ⟨hb,fun U hu => (he _ hu).trans (hu d ha hb)⟩
  rintro ⟨hb,he⟩
  have ha : a d ∉ S := fun ha => hh d _ _ ha had hb (.inl ⟨rfl,rfl⟩) he
  exact ⟨ha,fun U hu => (he _ hu).trans (hu d ha hb).symm⟩

theorem effective (ha : Active a b S q.val) : (h.graph p).Effective q := by
  obtain ⟨e,d,x,y,he,hd,ht,hu,ho⟩ := ha
  have hi := of_decide_eq_true he
  have hn := of_decide_eq_false hd
  simp only [Missing.inner,inc,mem_filter,mem_univ,true_and] at hi hn
  have hv := q.property
  have hx : x ∈ S := by unfold Touch at ht; grind
  have hy : y ∉ S := by unfold Touch at hu; grind
  obtain ⟨f,w,z,hw,hwn,hz,hf,hr⟩ := return_site hx hy ho
  obtain ⟨d',_,hd',ht'⟩ := h.touch (p:=p) hv hy hu
  obtain ⟨f',_,hf',hu'⟩ := h.touch (p:=p) hw hz hf
  exact ⟨d',f',_,_,hd',fun hh => hwn (congrArg Subtype.val (hf'.symm.trans hh)),
    ht',hu',h.route hr⟩

omit [DecidableEq E] in
theorem linked {i j : E} (hi : i ∈ outgoing a b S) (hj : j ∈ outgoing a b S)
    (hp : a i = p.val) (hq : a j = q.val) (hr : Along a b S (b i) (b j)) :
    (h.graph p).Linked p q := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hj
  obtain ⟨d,_,hd,ht⟩ := h.touch (p:=p) h₁ h₂ (e:=i) (.inl ⟨rfl,rfl⟩)
  obtain ⟨e,_,he,hu⟩ := h.touch (p:=p) h₃ h₄ (e:=j) (.inl ⟨rfl,rfl⟩)
  exact ⟨d,e,_,_,hd.trans (Subtype.ext hp),he.trans (Subtype.ext hq),ht,hu,h.route hr⟩

end Gap.Source.Shell
