import Gap.EarPrunedNetwork

/-! # Physical choices for the pruned network -/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Contraction
open scoped Classical
variable {V U E : Type} [Fintype V] [DecidableEq V] [Fintype U] [Fintype E]
  {G : SimpleGraph V} {C : Cover G} (P : Plan C.packing G)
  (A : P.tree.Augmented C.mandatory (Contraction.graph C.packing G) U E)

structure TrunkLabel where
  label : E → Edge C.packing G
  endpoints : ∀ e, C.exterior.joins (label e) (A.p (A.a e)) (A.p (A.b e))
  tree : ∀ e, A.p (A.b e) = P.tree.parent (A.p (A.a e)) →
    let k := A.p (A.a e)
    (label e).val = (P.lower k,P.upper k) ∨ (label e).val = (P.upper k,P.lower k)

theorem trunk_labels : Nonempty (TrunkLabel P A) := by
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
  exact ⟨f,hf,ht⟩

namespace TrunkLabel
variable {P A} (Y : TrunkLabel P A)

def prior := univ.image Y.label

lemma belongs (e : E) : Y.label e ∈ Y.prior := mem_image_of_mem _ (mem_univ _)

lemma unique : Function.Injective Y.label := by
  intro e d he
  have h₁ := Y.endpoints e
  have h₂ := Y.endpoints d
  rw [he] at h₁
  have hh : (A.p (A.a e) = A.p (A.a d) ∧ A.p (A.b e) = A.p (A.b d)) ∨
      (A.p (A.a e) = A.p (A.b d) ∧ A.p (A.b e) = A.p (A.a d)) := by
    unfold Ends.joins at h₁ h₂
    grind
  rcases hh with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact A.distinct _ _ (A.injective ha) (A.injective hb)
  have h := A.ordered e
  rw [A.injective ha,A.injective hb] at h
  exact (h.not_gt (A.ordered d)).elim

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

end TrunkLabel
end Gap.Ear
