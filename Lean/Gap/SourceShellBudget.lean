import Gap.SourceShellParity

/-! The full two-site construction in physical wiring coordinates.
The common law pays this member and meets every other gate request. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Missing
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]

structure OuterLaw (a b : E → V) (S : Finset V) (w : I → ℝ) (B : I → E → Bool) : Prop where
  pos : ∀ i, 0 ≤ w i
  prob : ∑ i, w i = 1
  even : ∀ i v, Even (chosen a b (B i) v)
  marginal : ∀ e, ¬(a e ∈ S ∧ b e ∈ S) → (∑ i, if B i e then w i else 0) = 2/3

def Shared (G : SimpleGraph V) (a b : E → V) (S : Finset V) (rank : V → ℕ)
    (budget : ℝ) : Prop :=
  ∀ P, Bundle P a b →
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → E → Bool) (m : I → V → V → ℕ),
      OuterLaw a b S w B ∧ Equipped P Sᶜ w B ∧
      (∀ i, Local G a b S ∅ rank (B i) (m i)) ∧
      ∑ i, w i * (3 * length (m i)) ≤ budget

omit [DecidableEq V] in
lemma even_mark (m : V → ℕ) :
    Even ((univ.filter fun v => Odd (m v)).card + ∑ v, m v) := by
  rw [card_filter,← sum_add_distrib]
  apply even_sum
  intro v _
  by_cases hh : Odd (m v)
  · rw [ite_eq_left hh,Nat.even_add]
    simpa using Nat.not_even_iff_odd.mpr hh
  simpa [hh] using Nat.not_odd_iff_even.mp hh

end Gap.Source

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Source.Shell
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
    (X : Wiring M G) {k : Member M} {p q : ↥(fiber k)} {i j : X.Wire}

lemma put_parity {C : Shell.Edge X.a X.b (fiber k) → Bool}
    {m : ↥(fiber k) → ↥(fiber k) → ℕ} {r s : Bool}
    {d e : Shell.Edge X.a X.b (fiber k)}
    (hd : Draw (inside k) ((X.shell k).graph p) p q d e r s C m) :
    (∀ v, Even (chosen X.a X.b (put C m) v)) ∧
    ∀ v : ↥(fiber k), Odd (marks X.a X.b (fiber k) (put C m) v.val) ↔
      Odd (((X.shell k).graph p).load C v) := by
  have hh (v : ↥(fiber k)) :
      Even (marks X.a X.b (fiber k) (put C m) v.val + ((X.shell k).graph p).load C v) := by
    rw [X.put_marks C m hd.symm hd.supp,Nat.even_add]
    exact (Nat.even_add.mp (even_mark (m v))).trans (Nat.even_add.mp (hd.parity v))
  constructor
  · intro v
    by_cases hv : v ∈ fiber k
    · exact ((X.shell k).inside (p:=p) (old C m) ⟨v,hv⟩).symm ▸ hh ⟨v,hv⟩
    rw [← (X.shell k).external (p:=p) (old C m) v hv]
    exact hd.external _
  intro v
  rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd]
  exact not_congr (Nat.even_add.mp (hh v))

lemma shared_of_realizable (ho : Descends X.a X.b (fiber k) X.level)
    (hout : X.outs k = {i,j}) (hi : X.a i = p.val) (hj : X.a j = q.val) (hne : i ≠ j)
    (he : i ∈ X.outs k) (hd : j ∈ X.outs k)
    (hr : ∀ P, ∀ h : Source.Requests ((X.shell k).graph p) P,
      Realizable (inside k) (h.register p) p q (.inl (outEdge hd)) (.inl (outEdge he))) :
    Shared G X.a X.b (fiber k) X.level (base k) := by
  intro P hP
  have h := (X.shell k).requests (p:=p) hP
  obtain ⟨r,s,I,f,w,C,m,_,_,_,hl,hg,hw,hc⟩ := h.shared (hr _ h)
  let B (u : I) := put (C u) (m u)
  let N (u : I) := append X.a X.b (fiber k) (reserve i r s) (B u) (m u)
  have hb (u : I) (e : Shell.Edge X.a X.b (fiber k)) : B u e.val = C u e := old _ _ _
  refine ⟨I,f,w,B,N,⟨hl.pos,hl.prob,fun u => (X.put_parity (hw u)).1,?_⟩,
    Shell.equipped hP hg hb,?_,?_⟩
  · intro e hh
    exact Eq.trans (sum_congr rfl fun u _ => by rw [← hb u (⟨e,hh⟩)]) (hl.marginal ⟨e,hh⟩)
  · intro u
    exact (hw u).localize X.physical ho (fun _ _ h => X.host h) hout hi hj hne
      (fun _ => hb u (outEdge he)) (fun _ => hb u (outEdge hd)) (X.put_parity (hw u)).2
  have len (u : I) : length (N u) =
      length (m u) + charge r (C u (outEdge he)) + charge s (C u (outEdge hd)) := by
    unfold N
    rw [paid_price hout hne,← hb u (outEdge he),← hb u (outEdge hd)]
    rfl
  simp_rw [len,mul_left_comm (w _ ) (3:ℝ),← mul_sum]
  rw [Fintype.card_coe] at hc
  unfold base
  linarith

end Gap.Ear.Wiring
