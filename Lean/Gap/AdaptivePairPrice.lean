import Gap.AdaptivePairRun

/-! # Cost and marginal identities across a two-edge cut -/
noncomputable section
namespace Gap.Adaptive.Policy.Side
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} (L : Side J) (h : J.WF)
    (C : (L.rev h).graph.Edge → Bool)
    (D : L.graph.Edge → Prop) (E : (L.rev h).graph.Edge → Prop)

lemma separate (A : J.Edge → ℝ) :
    ∑ g, A g = (∑ g ∈ L.internal, A g) + (∑ g ∈ (L.rev h).internal, A g) +
      A L.e + A L.f := by
  have hu : univ = (L.internal ∪ (L.rev h).internal) ∪ {L.e,L.f} := by
    ext g
    simp only [mem_univ,mem_union,mem_insert,mem_singleton,true_iff]
    exact or_assoc.mpr (L.splits g h)
  have hd : Disjoint L.internal (L.rev h).internal :=
    disjoint_left.mpr (fun _ hg => L.only hg)
  have hd' : Disjoint (L.internal ∪ (L.rev h).internal) {L.e,L.f} := by
    rw [disjoint_left]
    intro g hg hg'
    rw [mem_insert,mem_singleton] at hg'
    rcases hg' with rfl|rfl
    · exact (mem_union.mp hg).elim L.e_out (L.rev h).e_out
    exact (mem_union.mp hg).elim L.f_out (L.rev h).f_out
  rw [hu,sum_union hd',sum_union hd,sum_pair L.diff]
  ring

lemma split_charge : charge D =
    (∑ e ∈ L.internal, if D (L.ship e) then (1 : ℝ) else 0) + if D L.link then 1 else 0 := by
  rw [charge,← L.ids.sum_comp,Fintype.sum_option,
    sum_subtype L.internal (p:=fun e => e ∈ L.internal) (fun _ => Iff.rfl)
      (fun e => if D (L.ship e) then (1 : ℝ) else 0)]
  simp only [L.ship_keep,link,keep]
  exact add_comm _ _

lemma accounting (hd : ¬ D L.link) :
    charge (L.extra h C D E) = charge D + charge E + fee C (L.rev h).link := by
  unfold charge
  rw [L.separate h]
  have left (e) (he : e ∈ L.internal) :
      (if L.extra h C D E e then (1 : ℝ) else 0) = (if D (L.ship e) then 1 else 0) := by
    simp [L.extra_in h C D E he]
  have right (e) (he : e ∈ (L.rev h).internal) :
      (if L.extra h C D E e then (1 : ℝ) else 0) = (if E ((L.rev h).ship e) then 1 else 0) := by
    simp [L.extra_out h C D E he]
  have fee_eq : (if L.extra h C D E L.e then (1 : ℝ) else 0) = fee C (L.rev h).link := by
    rw [L.extra_e,fee];cases C (L.rev h).link <;> simp
  rw [sum_congr rfl left,sum_congr rfl right,fee_eq,L.extra_f]
  have h₁ := L.split_charge D
  have h₂ := (L.rev h).split_charge E
  rw [charge,ite_eq_right hd] at h₁
  rw [charge] at h₂
  linarith

variable {b : J.Edge} {X Y Z : Prop}

theorem merge (H : Valid b) (hb : b ∈ (L.rev h).internal)
    (hl : Feasible L.link X) (hr : Feasible ((L.rev h).ship b) Y) (hz : Z → X ∨ Y) :
    Feasible b Z := by
  obtain ⟨I,instI,p,B,D,hp,hd,h₁,h₂⟩ := hl
  obtain ⟨K,instK,q,C,E,hq,he,h₃,h₄⟩ := hr
  let A := fun i => B i L.link
  let F := fun j => C j (L.rev h).link
  have match_eq : ∀ d, mass p A d = mass q F d :=
    Coupling.binary hp.total hq.total (hp.marginals _) (hq.marginals _)
  let w := Coupling.law p q A F
  let U (i : Match A F) := L.bits h (B i.val.1) (C i.val.2)
  let V (i : Match A F) := L.extra h (C i.val.2) (D i.val.1) (E i.val.2)
  have law : Law J w U := by
    refine ⟨Coupling.nonneg hp.nonneg hq.nonneg,Coupling.one hp.nonneg hp.total match_eq,
      fun i => L.matching h _ _ H (hp.perfect _) (hq.perfect _) i.property,?_⟩
    intro g
    by_cases hg : g ∈ L.internal
    · simp only [U,bits,hg,ite_true]
      exact (Coupling.event_left hp.nonneg match_eq (fun i => B i (L.ship g))).trans
        (hp.marginals _)
    simp only [U,bits,hg,ite_false]
    exact (Coupling.event_right hq.nonneg match_eq (fun j => C j ((L.rev h).ship g))).trans
      (hq.marginals _)
  have add : 6 * ∑ i, w i * charge (V i) =
      6 * (∑ i, p i * charge (D i)) + 6 * (∑ j, q j * charge (E j)) + 2 := by
    have eq (i : Match A F) : charge (V i) = charge (D i.val.1) + charge (E i.val.2) +
        fee (C i.val.2) (L.rev h).link := L.accounting h _ _ _ (hd _).off
    simp only [eq,mul_add,sum_add_distrib,w]
    rw [Coupling.left hp.nonneg match_eq (fun i => charge (D i)),
      Coupling.right hq.nonneg match_eq (fun j => charge (E j)),
      Coupling.right hq.nonneg match_eq (fun j => fee (C j) (L.rev h).link),
      Flexible.cost hq]
    ring
  have size : (L.graph.verts.toFinset.card : ℝ) + (L.rev h).graph.verts.toFinset.card =
      J.verts.toFinset.card := by
    rw [L.verts,(L.rev h).verts];exact_mod_cast L.total
  refine ⟨_,_,w,U,V,law,fun i => L.restore h _ _ _ _ hb (hd _) (he _),by linarith,?_⟩
  intro h'
  rcases hz h' with hx|hy
  · linarith [h₂ hx]
  linarith [h₄ hy]

end Gap.Adaptive.Policy.Side
