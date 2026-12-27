import Gap.EarMultiHost

/-! # Physical choices for the pruned network -/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Contraction
open scoped Classical
variable {V U E : Type} [Fintype V] [DecidableEq V] [Fintype U] [Fintype E]
  {G : SimpleGraph V} {C : Cover G} (P : Plan C.packing G)
  (A : P.tree.Arcs C.mandatory (Contraction.graph C.packing G) C.Twins U E)

structure ArcLabel where
  label : E → Edge C.packing G
  endpoints : ∀ e, C.exterior.joins (label e) (A.p (A.a e)) (A.p (A.b e))
  unique : Function.Injective label
  tree : ∀ k, P.tree.Kept C.mandatory k → k ≠ P.tree.root →
    ∃ e, A.p (A.a e) = k ∧ A.p (A.b e) = P.tree.parent k ∧
      ((label e).val = (P.lower k,P.upper k) ∨ (label e).val = (P.upper k,P.lower k))

theorem arc_labels : Nonempty (ArcLabel P A) := by
  have H (e : E) : ∃ d, C.exterior.joins d (A.p (A.a e)) (A.p (A.b e)) ∧
      (A.p (A.b e) = P.tree.parent (A.p (A.a e)) →
        let k := A.p (A.a e)
        d.val = (P.lower k,P.upper k) ∨ d.val = (P.upper k,P.lower k)) := by
    by_cases h : A.p (A.b e) = P.tree.parent (A.p (A.a e))
    · have hadj := P.adj _ (A.tail_ne e)
      have hne : C.owner (P.lower (A.p (A.a e))) ≠ C.owner (P.upper (A.p (A.a e))) := by
        change part _ _ ≠ part _ _
        rw [P.lo,P.hi,← h]
        exact (A.physical e).ne
      obtain ⟨d,hd,he⟩ := host_label hadj hne
      rw [P.lo,P.hi,← h] at hd
      exact ⟨d,hd,fun _ => he⟩
    obtain ⟨_,d,hd⟩ := host_adj (A.physical e)
    exact ⟨d,hd,fun hx => (h hx).elim⟩
  choose f hf ht using H
  let rep (e : E) := (show ∃ d, A.a d = A.a e ∧ A.b d = A.b e from ⟨e,rfl,rfl⟩).choose
  have rep_spec (e : E) : A.a (rep e) = A.a e ∧ A.b (rep e) = A.b e :=
    (show ∃ d, A.a d = A.a e ∧ A.b d = A.b e from ⟨e,rfl,rfl⟩).choose_spec
  have congr (e d : E) (ha : A.a e = A.a d) (hb : A.b e = A.b d) :
      rep e = rep d := by simp [rep,ha,hb]
  have fixed (e : E) := congr (rep e) e (rep_spec e).1 (rep_spec e).2
  have pick (e : E) : ∃ y, C.exterior.joins y (A.p (A.a e)) (A.p (A.b e)) ∧
      (rep e = e → y = f (rep e)) ∧ (rep e ≠ e → y ≠ f (rep e)) := by
    by_cases h : rep e = e
    · exact ⟨f e,hf _,by simp [h]⟩
    have hp := (A.distinct e (rep e) (rep_spec e).1.symm (rep_spec e).2.symm).resolve_left (Ne.symm h)
    obtain ⟨y,hy,hne⟩ := hp (f (rep e)) (by rw [← (rep_spec e).1,← (rep_spec e).2]; exact hf _)
    exact ⟨y,hy,fun he => (h he).elim,fun _ => hne⟩
  choose g hg hg₀ hg₁ using pick
  refine ⟨g,hg,?_,?_⟩
  · intro e d he
    have h₁ := hg e
    have h₂ := hg d
    rw [he] at h₁
    have hh : (A.p (A.a e) = A.p (A.a d) ∧ A.p (A.b e) = A.p (A.b d)) ∨
        (A.p (A.a e) = A.p (A.b d) ∧ A.p (A.b e) = A.p (A.a d)) := by
      unfold Ends.joins at h₁ h₂
      grind
    rcases hh with ⟨ha,hb⟩|⟨ha,hb⟩
    · have ha := A.injective ha
      have hb := A.injective hb
      have hr := congr e d ha hb
      by_cases h : rep e = e
      · by_cases hd : rep d = d
        · exact h.symm.trans (hr.trans hd)
        exact (hg₁ d hd (he.symm.trans ((hg₀ e h).trans (congrArg f hr)))).elim
      by_cases hd : rep d = d
      · exact (hg₁ e h (he.trans ((hg₀ d hd).trans (congrArg f hr.symm)))).elim
      have hn : rep e ≠ d := hr ▸ hd
      by_cases hk : P.tree.Kept C.mandatory (A.p (A.a e))
      · exact A.trunk _ hk (A.tail_ne e) (rep e) e d (rep_spec e).1 rfl ha.symm h hn
      exact (A.remote _ hk).unique rfl ha.symm
    have h := A.ordered e
    rw [A.injective ha,A.injective hb] at h
    exact (h.not_gt (A.ordered d)).elim
  intro k hk hn
  obtain ⟨e,he,he'⟩ := A.tree k hk hn
  have ha := (congrArg A.p (rep_spec e).1).trans he
  have hb := (congrArg A.p (rep_spec e).2).trans he'
  refine ⟨rep e,ha,hb,?_⟩
  have hs := ht (rep e) (hb.trans (congrArg _ ha.symm))
  dsimp only at hs
  rw [ha] at hs
  rw [hg₀ _ (fixed _),fixed]
  exact hs

namespace ArcLabel
variable {P A} (Y : ArcLabel P A)

def prior := univ.image Y.label

lemma belongs (e : E) : Y.label e ∈ Y.prior := mem_image_of_mem _ (mem_univ _)

lemma solid : noBridge (startF C.exterior Y.prior) (stopF C.exterior Y.prior) := by
  intro S d hd hd'
  by_contra! hn
  have hall (e : E) (he : Y.label e ≠ d.val) :
      A.p (A.a e) ∈ S ↔ A.p (A.b e) ∈ S := by
    have hh := hn ⟨Y.label e,Y.belongs e⟩ (fun h => he (congrArg Subtype.val h))
    apply (same_iff (Y.endpoints e) (· ∈ S)).mp
    simp only [startF,stopF] at hh
    change C.exterior.a (Y.label e) ∈ S ↔ C.exterior.b (Y.label e) ∈ S
    tauto
  have h := pass A.safe Y.unique (fun u => A.p u ∈ S) d.val hall
  obtain ⟨e,_,he⟩ := mem_image.mp d.property
  have hh := (same_iff (Y.endpoints e) (· ∈ S)).mpr (h e)
  rw [he] at hh
  exact hd' (hh.mp hd)

lemma earlier : Earlier C.exterior A.late Y.prior := by
  refine ⟨⟨P.tree.root,A.kept (.inl rfl)⟩,?_,?_,Y.solid⟩
  · intro d hd
    obtain ⟨e,_,rfl⟩ := mem_image.mp hd
    rcases Y.endpoints e with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
      rw [ha,hb] <;> exact ⟨A.visited _,A.visited _⟩
  intro c hc i hi j hj
  have h := A.agrees c (fun e => (same_iff (Y.endpoints e) c).mp (hc _ (Y.belongs e)))
  obtain ⟨u,rfl⟩ := A.of_visited hi
  obtain ⟨v,rfl⟩ := A.of_visited hj
  exact (h u).trans (h v).symm

end ArcLabel
end Gap.Ear
