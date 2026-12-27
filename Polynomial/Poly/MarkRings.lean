import Poly.MarkOrderPrice
import Poly.MarkTriple
import Gap.JoinResidual

/-! # Reduction of direct price tests to unfunded sources and cubic outlets -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {G : MGraph} {v : Fin n} {q : Bool}
  {s w : List ℕ} {P : Fin n → Finset X.Wire} {c : ℝ}


noncomputable section

def ShortSource (X : Wiring C.packing M) (k : C.Piece) : Prop :=
  (C.Ordinary k ∨ C.RingMember k) ∧ C.allowance k = 0 ∧ ¬X.Free k

def ShortPair (X : Wiring C.packing M) (k : C.Piece) : Prop :=
  C.RingMember k ∧ X.CubicPair k ∧ C.allowance k < if X.Free k then 1 else 2

theorem funded_source (hp : ¬Contraction.Plain k) (h : ¬ShortSource X k) :
    1 ≤ C.allowance k ∨ X.Free k := by
  by_cases hx : X.Free k
  · exact .inr hx
  left
  by_cases ha : C.allowance k = 0
  · have ho : ¬C.Ordinary k := fun ho => h ⟨.inl ho,ha,hx⟩
    have hr : ¬C.RingMember k := fun hr => h ⟨.inr hr,ha,hx⟩
    have hcl := C.cycle_piece hp hr
    exact C.paid_allowance (A:=k) (fun hd => ho ⟨hcl,hd,C.ordinary _ hcl hd⟩)
  omega

theorem classified_root (he : X.outs k = ∅) (h : ¬ShortSource X k) :
    Price X k true (base k - 4 + 2 * C.allowance k) := by
  apply free_root_price he
  exact or_iff_not_imp_left.mpr fun hp => funded_source hp h

theorem regular_or_cubic (hp : ¬Contraction.Plain k)
    (h₁ : 1 ≤ (X.outs k).card) (h₂ : (X.outs k).card ≤ 2)
    (h : (X.outs k).card = 2 → X.Through k ∨ X.Separate k) :
    Light X k ∨ C.RingMember k ∧ X.CubicPair k := by
  obtain ⟨e,he⟩ := card_pos.mp h₁
  by_cases hn : (X.outs k).card = 1
  · refine .inl (.inl ⟨e,he,X.single_separate _ hn,?_⟩)
    exact fun d hd hne => (hne (card_le_one.mp hn.le _ hd _ he)).elim
  have ht : (X.outs k).card = 2 := by omega
  rcases X.together_or_separate k h₂ with hs|⟨v,hv,hv'⟩
  · by_cases hthin : X.ThinPair k
    · obtain ⟨d,hd,hh⟩ := hthin
      exact .inl (.inl ⟨d,hd,hs,hh⟩)
    right
    have hh (i) (hi : i ∈ X.outs k) : (X.insideAt k (X.a i)).card = 3 := by
      apply (X.degree_range _ hp _ (mem_filter.mp hi).2.1).resolve_left
      intro hh
      obtain ⟨d,hde⟩ := card_eq_one.mp (show ((X.outs k).erase i).card = 1 by
        rw [card_erase_of_mem hi,ht])
      have h₀ : X.outs k = {i,d} := by rw [← hde,insert_erase hi]
      apply hthin
      refine ⟨d,by simp [h₀],?_⟩
      intro f hf hne
      simp only [h₀,mem_insert,mem_singleton] at hf
      rw [hf.resolve_right hne,hh]
    refine ⟨?_,ht,hs,hh⟩
    by_contra hr
    have hv := (mem_filter.mp he).2.1
    have ho : C.owner (X.a e) = k := mem_fiber.mp hv
    have hc : ¬C.Corner (X.a e) := fun h => hr ⟨_,ho,h⟩
    have h' := C.noncorner (i:=X.a e) (ho.symm ▸ hp) hc
    have h₃ := hh _ he
    rw [insideAt,X.inner_card k _ hv,h'.2,h'.1] at h₃
    contradiction
  refine .inl (.inr ⟨v,hv,hv',(h ht).resolve_right ?_⟩)
  intro hi
  obtain ⟨i,j,hne,hout⟩ := card_eq_two.mp ht
  have hi' : i ∈ X.outs k := by simp [hout]
  have hj : j ∈ X.outs k := by simp [hout]
  exact hne (hi hi' hj ((hv'.2 _ hi').trans (hv'.2 _ hj).symm))

theorem classified_good (hg : TwoConnected M) (ha : X.GoodAt k)
    (hp : ¬Contraction.Plain k → (X.outs k).card = 2 → X.Through k ∨ X.Separate k)
    (h : ¬ShortSource X k) (hc : ¬ShortPair X k) :
    Price X k false (base k + 2 * C.allowance k) := by
  by_cases hk : Contraction.Plain k
  · exact good_price hg ha (.inl hk)
  rcases regular_or_cubic hk ha.2.1 ha.2.2.1 (hp hk) with hl|⟨hr,ht⟩
  · exact light_price hg ha hl (funded_source hk h)
  have hh : (if X.Free k then 1 else 2) ≤ C.allowance k :=
    le_of_not_gt fun h' => hc ⟨hr,ht,h'⟩
  apply order_price hg ha
  right
  unfold orderCost
  split_ifs at * <;> omega

end
end Poly.Layout.Mandate
