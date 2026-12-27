import Poly.OrderDraft
import Poly.QuietSheetSpec
import Gap.AccountsAppend
import Poly.ScopeKept

namespace Poly.Layout.Mandate
open Finset Gap Gap.Assembly Gap.Accounts Gap.Labelled Gap.Missing Gap.Circle.Stem Poly.Outer.Direct
open scoped Classical

variable {n : ℕ} {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]
    {G : SimpleGraph (Fin n)} {a b A B : E → Fin n} {f rank : Fin n → ℕ}
    {S R U Z : Finset (Fin n)} {P : Fin n → Finset E} {C : I → E → Bool}
    {p : I → ℝ} {D F : I → Piece (Fin n)} {c d : ℝ}


def Sector (G : SimpleGraph (Fin n)) (A B : E → Fin n) (S R U : Finset (Fin n))
    (f rank : Fin n → ℕ) (p : I → ℝ) (C : I → E → Bool) (D : I → Piece (Fin n)) (c : ℝ) :=
  ∃ M : I → Piece (Fin n),
    (∀ i u v, M i u v = M i v u) ∧
    (∀ i u v, ¬G.Adj u v → M i u v = 0) ∧
    (∀ i v, Even (deg (M i) v + Accounts.bill A B U (C i) v)) ∧
    (∀ i T, T ⊆ S → Disjoint T R → ∀ v ∈ T, v ∈ U → (∀ j ∈ T, f v ≤ f j) →
      ∃ x ∈ T, ∃ y ∉ T, 0 < M i x y ∧ (y ∈ S ∨ rank y < rank x)) ∧
    (∀ i u v, Even (M i u v + charged A B U (C i) u v + D i u v)) ∧
    ∑ i, p i * (3 * Gap.length (M i)) ≤ c

omit [DecidableEq E] [Fintype E] in
theorem Sector.count (h : Disjoint U Z) (L : Finset E) (Q : E → Prop) [DecidablePred Q] :
    (L.filter (fun e => A e ∈ U ∪ Z ∧ Q e)).card =
    (L.filter (fun e => A e ∈ U ∧ Q e)).card + (L.filter (fun e => A e ∈ Z ∧ Q e)).card := by
  rw [card_filter,card_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have hh := @disjoint_left.mp h (A e)
  simp only [mem_union]
  split_ifs <;> grind

theorem Sector.combine (hu : Sector G A B S R U f rank p C D c)
    (hz : Sector G A B S R Z f rank p C F d) (h : Disjoint U Z) :
    Sector G A B S R (U ∪ Z) f rank p C (fun i u v => D i u v + F i u v) (c + d) := by
  obtain ⟨M,hs,hh,hp,he,hr,hc⟩ := hu
  obtain ⟨N,hs',hh',hp',he',hr',hc'⟩ := hz
  let W := fun i u v => M i u v + N i u v
  have hd (i v) : deg (W i) v = deg (M i) v + deg (N i) v := sum_add_distrib
  refine ⟨W,fun i u v => congrArg₂ Nat.add (hs i u v) (hs' i u v),
    fun i u v hn => by simp [W,hh i u v hn,hh' i u v hn],?_,?_,?_,?_⟩
  · intro i v
    unfold Accounts.bill
    rw [hd,Sector.count h,add_add_add_comm]
    exact (hp i v).add (hp' i v)
  · intro i T ht ht' v hv hm hj
    rcases mem_union.mp hm with h|h
    · obtain ⟨x,hx,y,hy,hh,hw⟩ := he i T ht ht' v hv h hj
      exact ⟨x,hx,y,hy,lt_of_lt_of_le hh (Nat.le_add_right _ _),hw⟩
    obtain ⟨x,hx,y,hy,hh,hw⟩ := he' i T ht ht' v hv h hj
    exact ⟨x,hx,y,hy,lt_of_lt_of_le hh (Nat.le_add_left _ _),hw⟩
  · intro i u v
    unfold charged
    rw [Sector.count h]
    unfold W
    rw [add_add_add_comm (M i u v),add_add_add_comm]
    exact (hr i u v).add (hr' i u v)
  have hl (i) : Gap.length (W i) = Gap.length (M i) + Gap.length (N i) := by
    simp only [Gap.length,hd,Nat.cast_add,sum_add_distrib,add_div]
  simp only [hl,mul_add,sum_add_distrib]
  exact add_le_add hc hc'

end Poly.Layout.Mandate
