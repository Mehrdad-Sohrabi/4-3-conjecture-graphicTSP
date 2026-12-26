import Gap.JoinFrame

/-! # Outside paths survive a simultaneous contraction and all registered splits -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly _root_.Gap.Collapse
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M}

namespace Hybrid
variable (H : Hybrid X)

open Source
variable {S : Finset (Point M)}
  (hs : ∀ e, H.l e ≠ .inr k → H.r e ≠ .inr k → (H.l e ∈ S ↔ H.r e ∈ S))

include hs in
lemma constant_edge (e : Missing.Label H.P) (ha : part M (H.a e).1 ≠ k) (hb : part M (H.b e).1 ≠ k) :
    H.fold (H.a e) ∈ S ↔ H.fold (H.b e) ∈ S := by
  by_cases h : H.fold (H.a e) = H.fold (H.b e)
  · rw [h]
  let f : H.Edge := ⟨e,h⟩
  have hl : H.left f ≠ .inr k := fun hx => ha ((H.group_fold _).symm.trans (congrArg group hx))
  have hr : H.right f ≠ .inr k := fun hx => hb ((H.group_fold _).symm.trans (congrArg group hx))
  have he : (H.l f = H.left f ∧ H.r f = H.right f) ∨
      (H.r f = H.left f ∧ H.l f = H.right f) := H.orient f
  change H.left f ∈ S ↔ H.right f ∈ S
  specialize hs f
  grind

include hs in
lemma away_pin (x : V) (hx : part M x ≠ k) (e : X.Wire) :
    H.fold (pin H.P x e) ∈ S ↔ H.fold (x,false) ∈ S := by
  by_cases he : e ∈ H.P x
  · rw [pin,decide_eq_true he]
    exact H.constant_edge hs (.inr ⟨x,⟨e,he⟩⟩) hx hx
  simp [pin,he]

include hs in
lemma away_fiber {x y : V} (he : part M x = part M y) (hx : part M x ≠ k) :
    H.fold (x,false) ∈ S ↔ H.fold (y,false) ∈ S := by
  have h (i j) (hij : (Contraction.core M).Adj i j) :
      (part M i ≠ k → H.fold (i,false) ∈ S) ↔ (part M j ≠ k → H.fold (j,false) ∈ S) := by
    have h₁ := (internal.mp hij).2
    rw [h₁]
    apply imp_congr_right
    intro hj
    have hi : part M i ≠ k := h₁ ▸ hj
    obtain ⟨e,he⟩ := X.kept hij
    have h₂ : (H.A e = i ∧ X.b e = j) ∨ (H.A e = j ∧ X.b e = i) := by
      rw [H.dir.fixed e (by unfold Ends.joins at he;grind)]
      exact he
    have ha : part M (H.A e) ≠ k := by grind
    have hb : part M (X.b e) ≠ k := by grind
    have h₃ : H.fold (pin H.P (H.A e) e) ∈ S ↔ H.fold (pin H.P (X.b e) e) ∈ S :=
      H.constant_edge hs (.inl e) ha hb
    rw [H.away_pin hs _ ha,H.away_pin hs _ hb] at h₃
    grind
  simpa [hx,show part M y ≠ k from he ▸ hx] using Wiring.constant
    (p:=fun v => part M v ≠ k → H.fold (v,false) ∈ S) h he

lemma labeled (d : ↥X.labels) :
    (∃ x e, H.l (H.embed d) = H.fold (pin H.P x e)) ∧
    (∃ y f, H.r (H.embed d) = H.fold (pin H.P y f)) := by
  unfold l r
  split
  · exact ⟨⟨H.A (.inr d),.inr d,rfl⟩,⟨X.b (.inr d),.inr d,rfl⟩⟩
  exact ⟨⟨X.b (.inr d),.inr d,rfl⟩,⟨H.A (.inr d),.inr d,rfl⟩⟩

lemma station (hk : k ∈ H.T) :
    Station X.firstEnd X.lastEnd k H.l H.r (.inr k) H.embed := by
  have left (d) := (H.endpoints (H.embed d) hk).1.trans (by rw [(H.matchEnds d).1])
  have right (d) := (H.endpoints (H.embed d) hk).2.trans (by rw [(H.matchEnds d).2])
  refine ⟨left,right,fun e => H.external e hk,?_⟩
  have lift (d i) (hh : Touch X.firstEnd X.lastEnd k d i) :
      ∃ u, Touch H.l H.r (.inr k) (H.embed d) u ∧ group u = i ∧ i ≠ k ∧
        ∃ x e, u = H.fold (pin H.P x e) := by
    have hn : X.firstEnd d ≠ X.lastEnd d := Contraction.loopless d.val
    rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨_,.inl ⟨(left d).mpr h₁,rfl⟩,(H.matchEnds d).2.trans h₂,by grind,(H.labeled d).2⟩
    exact ⟨_,.inr ⟨(right d).mpr h₁,rfl⟩,(H.matchEnds d).1.trans h₂,by grind,(H.labeled d).1⟩
  intro e f i j hi hj hout
  obtain ⟨u,hu,hu',hik,huu⟩ := lift _ _ hi
  obtain ⟨v,hv,hv',hjk,hvv⟩ := lift _ _ hj
  refine ⟨u,v,hu,hv,?_⟩
  intro S hS
  let T := (univ.filter (fun w : V => H.fold (w,false) ∈ S)).image (part M)
  have mem (w) (hw : ∃ x e, w = H.fold (pin H.P x e)) (hne : group w ≠ k) :
      group w ∈ T ↔ w ∈ S := by
    obtain ⟨x,d,rfl⟩ := hw
    rw [H.group_fold] at hne ⊢
    change part M x ∈ T ↔ _
    rw [H.away_pin hS x hne]
    constructor
    · intro h
      obtain ⟨z,hz,he⟩ := mem_image.mp h
      exact (H.away_fiber hS he.symm hne).mpr (mem_filter.mp hz).2
    exact fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  rw [← mem _ huu (by rwa [hu']),← mem _ hvv (by rwa [hv']),hu',hv']
  apply hout
  intro d hd hd'
  rw [← (H.matchEnds d).1] at hd
  rw [← (H.matchEnds d).2] at hd'
  rw [← (H.matchEnds d).1,← (H.matchEnds d).2]
  rw [mem _ (H.labeled d).1 hd,mem _ (H.labeled d).2 hd']
  exact hS _ (mt (left d).mp (by rwa [← (H.matchEnds d).1]))
    (mt (right d).mp (by rwa [← (H.matchEnds d).2]))

end Hybrid
end Gap.Ear.Wiring

