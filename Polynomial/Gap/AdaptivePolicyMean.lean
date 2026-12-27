import Gap.AdaptivePolicy

/-! # The strict saving before rounding or subdividing the completed kernel -/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {z c : ℕ} {b : J.Edge}
    {I X Y : Type} [Fintype I] {p : I → ℝ} {B : I → J.Edge → Bool} {strict : Prop}

lemma price (r : ℕ → ℕ) (B : J.Edge → Bool) :
    charge (doubles r B) = ∑ e, fee B e * reserved r e := by
  apply sum_congr rfl
  intro e _
  cases he : B e <;> simp [fee,reserved,doubles,he]

lemma mean (h : Regular J) (hb : Joins b z c) (R : Placement J z c) (hl : Law J p B) :
    6 * (∑ i, p i * charge (doubles R.rank (B i))) = J.verts.toFinset.card - (2 : ℝ) := by
  simp only [price,mul_sum,← mul_assoc]
  rw [sum_comm]
  have hh (e : J.Edge) : (∑ i, 6 * p i * fee (B i) e * reserved R.rank e) =
      2 * reserved R.rank e := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    simp_rw [← mul_assoc]
    rw [← sum_mul,Flexible.cost hl];ring
  rw [sum_congr rfl (fun e _ => hh e),← mul_sum,count h hb]

lemma movement (F : Family J z c X Y) (B : J.Edge → Bool)
    (hB : IsPerfectMatching J (fun j => B j = false)) (x : X) (y : Y) :
    charge (doubles (F.place x y).rank B) =
       (∑ j, fee B j * F.baseline j) - 1 + fee B (F.C x).spare + fee B (F.D y).spare := by
  have hm (e) : ∑ j, fee B j * mark e j = fee B e := by simp [mark,mul_ite]
  have he := sum_congr (s₁ := univ) rfl (fun j _ => congrArg (fun r : ℝ => fee B j * r)
    (F.rule x y j))
  simp only [mul_add,sum_add_distrib,hm] at he
  have ht : fee B (F.D y).left + fee B (F.D y).right + fee B (F.D y).spare = 1 :=
    (F.D y).matching B hB
  rw [price]
  linarith

theorem good (h : Regular J) (hb : Joins b z c) (hg : Cut.Good J z c) :
    Feasible b strict := by
  obtain ⟨X,Y,F,I,inst,p,B,x,y,hl,hfee⟩ := hg
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, p i) ≠ 0 by rw [hl.total];norm_num)
  let u := x i
  let v := y i
  let D := fun k => doubles (F.place (x k) (y k)).rank (B k)
  have point (k) : p k * charge (D k) =
      p k * charge (doubles (F.place u v).rank (B k)) +
      p k * (fee (B k) (F.C (x k)).spare + fee (B k) (F.D (y k)).spare) -
      p k * fee (B k) (F.C u).spare - p k * fee (B k) (F.D v).spare := by
    unfold D
    rw [movement F _ (hl.perfect k),movement F _ (hl.perfect k)]
    ring
  have strict' : 6 * (∑ k, p k * charge (D k)) < J.verts.toFinset.card - (3 : ℝ) := by
    rw [sum_congr rfl (fun k _ => point k),sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
      Flexible.cost hl,Flexible.cost hl]
    linarith [mean h hb (F.place u v) hl]
  exact ⟨I,inst,p,B,D,hl,fun k => run h hb (F.place _ _) (hl.perfect k),
    by linarith,fun _ => strict'⟩

theorem cubic (h : Cubic3 J) (b : J.Edge) (hs : strict → 3 ≤ J.verts.toFinset.card) :
    Feasible b strict := by
  let z := (J.ends b).1
  let c := (J.ends b).2
  have hb : Joins b z c := Or.inl rfl
  by_cases hn : strict
  · rcases Cut.either_good h (hs hn) hb with hg|hg
    · exact good (Regular.of3 h) hb hg
    exact good (Regular.of3 h) (Or.symm hb) hg
  obtain ⟨I,inst,p,B,hl⟩ := Cut.law h
  obtain ⟨hz,hc,hne⟩ := vertices h.wf hb
  obtain ⟨r,hr⟩ := Cut.num_id (fun i _ => h.three.delete h.wf i)
    (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hc) hne
  let R := Cut.make h hr
  exact ⟨I,inst,p,B,fun i => doubles R.rank (B i),hl,fun i => run (Regular.of3 h) hb R
    (hl.perfect i),(mean (Regular.of3 h) hb R hl).le,fun h' => (hn h').elim⟩

end Gap.Adaptive.Policy
