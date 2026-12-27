import Poly.MarkRound
import Poly.MarkOutput

/-! # Budget entries for ordinary members

The two timed centers of an odd ear exchange one unit. Other cycle
members need just the direct price, the circuit price, a local state
with at most three active sites or a pivot. -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section


def exitFee (X : Wiring C.packing M) (k : C.Piece) := 2 * ((X.outs k).card : ℝ) + 2

def TwoSite (X : Wiring C.packing M) (k : C.Piece) (c : ℝ) :=
  ∃ (W : Wheel M k) (p a : Fin (fiber k).card) (b : ℝ), p ≠ a ∧ X.Active k (W.point p) ∧
    (∀ v ∈ fiber k, v ≠ W.point p → v ≠ W.point a → ¬ X.Active k v) ∧
    W.Affordable p a b ∧ base k - b + exitFee X k ≤ c

def ThreeSite (X : Wiring C.packing M) (k : C.Piece) (c : ℝ) :=
  ∃ W : Wheel M k, (X.activeSet W).card = 3 ∧
    (base k - 6 + exitFee X k ≤ c ∨
      (X.OnlyOut k ∧ (X.outs k).card = 3 ∧ base k ≤ c))

def ClosedSite (X : Wiring C.packing M) (k : C.Piece) (c : ℝ) :=
  ∃ W : Wheel M k, X.activeSet W = ∅ ∧ 3 * ((fiber k).card : ℝ) + exitFee X k ≤ c

def Terminal (X : Wiring C.packing M) (k : C.Piece) (c : ℝ) :=
  TwoSite X k c ∨ ThreeSite X k c ∨ ClosedSite X k c

def Menu (X : Wiring C.packing M) (k : C.Piece) (c : ℝ) :=
  Price X k false c ∨
  (base k ≤ c ∧ ∀ v, Physical.charge X v k ≤ 2) ∨
  Terminal X k c ∨
  (Nonempty (X.Pivot k) ∧ base k ≤ c)

theorem arm_entry (h : (X.outs k).card = 1) : Menu X k (base k) := by
  refine .inr (.inl ⟨le_rfl,fun _ => ?_⟩)
  unfold Physical.charge
  split <;> omega

theorem odd_entry (W : Wheel M k) (ht : Three W.rim)
    (hcost : base k - 5 + exitFee X k ≤ c) : Terminal X k c := by
  rcases (X.active_bound W ht).eq_or_lt with h|h
  · exact .inr (.inl ⟨W,h,.inl (by linarith)⟩)
  have hf : (X.activeSet W).card ≤ 2 := by omega
  rcases eq_empty_or_nonempty (X.activeSet W) with h|⟨p,hp⟩
  · refine .inr (.inr ⟨W,h,?_⟩)
    have hq : 5 ≤ ((fiber k).card : ℝ) := by
      have := W.large
      obtain ⟨r,hr⟩ := ht.1
      change (fiber k).card = _ at hr
      exact_mod_cast (show 5 ≤ (fiber k).card by omega)
    unfold base at hcost
    linarith
  obtain ⟨a,hpa,hs⟩ : ∃ a, p ≠ a ∧ X.activeSet W ⊆ {p,a} := by
    by_cases he : ∃ a ∈ X.activeSet W, p ≠ a
    · obtain ⟨a,ha,hpa⟩ := he
      have heq : {p,a} = X.activeSet W := eq_of_subset_of_card_le
        (insert_subset hp (singleton_subset_iff.mpr ha)) (by rwa [card_pair hpa])
      exact ⟨_,hpa,heq.ge⟩
    push Not at he
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (s := {p}) (t := univ)
      (by rw [card_singleton,card_univ,Fintype.card_fin];have := W.large;omega)
    exact ⟨a,Ne.symm (mt mem_singleton.mpr ha),fun i hi => mem_insert.mpr (.inl (he _ hi).symm)⟩
  refine .inl ⟨W,p,a,5,hpa,(X.active_mem _ _).mp hp,?_,W.odd_short hpa ht.1,hcost⟩
  intro v hv hvp hva ha
  obtain ⟨i,hi,rfl⟩ := X.physical_site W hv ha
  rcases mem_insert.mp (hs hi) with rfl|h
  · contradiction
  exact hva (congrArg _ (mem_singleton.mp h))

theorem spoke_entry (W : Wheel M k) (ht : Three W.rim) (ho : X.OnlyOut k)
    (h₃ : (X.outs k).card = 3)
    (ha : ∃ p a c, p ≠ a ∧ p ≠ c ∧ a ≠ c ∧ Effective X.labels W.rim p ∧
      Effective X.labels W.rim a ∧ Effective X.labels W.rim c) :
    Menu X k (base k) := by
  refine .inr (.inr (.inl (.inr (.inl ⟨W,?_,.inr ⟨ho,h₃,le_rfl⟩⟩))))
  obtain ⟨p,a,c,hp,hc,hac,h₁,h₂,h₃⟩ := ha
  have hs : ({p,a,c} : Finset (Fin (fiber k).card)) ⊆ X.activeSet W :=
    insert_subset ((X.active_mem _ _).mpr (X.activate W C.subcubic h₁))
      (insert_subset ((X.active_mem _ _).mpr (X.activate W C.subcubic h₂))
        (singleton_subset_iff.mpr ((X.active_mem _ _).mpr (X.activate W C.subcubic h₃))))
  exact le_antisymm (X.active_bound W ht)
    (le_trans (card_eq_three.mpr ⟨_,_,_,hp,hc,hac,rfl⟩).symm.le (card_le_card hs))

end
end Poly.Layout.Mandate
