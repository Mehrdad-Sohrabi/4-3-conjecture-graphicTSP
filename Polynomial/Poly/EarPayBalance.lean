import Poly.InsideFinal

/-! # Budget transfers between twin centers use the same output rows -/
namespace Poly.Layout.EarPay
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section


variable {T U : Finset C.Piece}

/-- The only negative charges are one-exit odd members with three ports. -/
def Regular (X : Wiring C.packing M) (k : C.Piece) :=
  (X.outs k).card = 1 ∨ X.Admissible k ∨
  (∃ e d : ↥X.labels, X.outs k = {.inr e,.inr d} ∧ X.PairAt C.coordinates k e d) ∨
  Mandate.ThreeSite X k (base k)

def Menu (X : Wiring C.packing M) (k : C.Piece) (z : ℝ) :=
  (z = base k ∧ Regular X k) ∨
  (∃ W : Wheel M k, Three W.rim ∧ (((X.outs k).card = 1 ∧ z = base k - 1) ∨
    ((X.outs k).card = 2 ∧ z = base k + 1)))

theorem arm_entry (h : (X.outs k).card = 1) : Menu X k (base k) :=
  .inl ⟨rfl,.inl h⟩

def rate (X : Wiring C.packing M) (k : C.Piece) :=
  if Menu X k (base k - 1) then base k - 1
  else if Menu X k (base k) then base k else base k + 1

def Settles (X : Wiring C.packing M) (U : Finset C.Piece) :=
  (∀ k ∈ U, Menu X k (rate X k)) ∧ ∑ k ∈ U, rate X k ≤ ∑ k ∈ U, base k

def Balanced (X : Wiring C.packing M) (U : Finset C.Piece) :=
  X.OrdinaryGroup U ∧ Settles X (U.filter C.Ordinary)

theorem rate_of_base (h : Menu X k (base k)) :
    Menu X k (rate X k) ∧ rate X k ≤ base k := by
  unfold rate
  split
  · exact ⟨by assumption,by linarith⟩
  exact ⟨h,le_rfl⟩

theorem settled (h : ∀ k ∈ U, Menu X k (base k)) : Settles X U :=
  ⟨fun k hk => (rate_of_base (h k hk)).1,
    sum_le_sum (fun k hk => (rate_of_base (h k hk)).2)⟩

theorem twin {i j : C.Piece} (hne : i ≠ j)
    (hi : Menu X i (base i + 1)) (hj : Menu X j (base j - 1)) : Settles X {i,j} := by
  have hj' : rate X j = base j - 1 := ite_eq_left hj
  have hi' : Menu X i (rate X i) ∧ rate X i ≤ base i + 1 := by
    unfold rate
    split
    · exact ⟨by assumption,by linarith⟩
    split
    · exact ⟨by assumption,by linarith⟩
    exact ⟨hi,le_rfl⟩
  constructor
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hi'.1
    rwa [hj']
  rw [sum_pair hne,sum_pair hne,hj']
  linarith [hi'.2]

theorem Settles.join (hu : U ⊆ T) (h : Settles X U) (h' : Settles X (T \ U)) :
    Settles X T := by
  constructor
  · intro k hk
    by_cases hm : k ∈ U
    · exact h.1 _ hm
    exact h'.1 _ (mem_sdiff.mpr ⟨hk,hm⟩)
  have hh := add_le_add h'.2 h.2
  rwa [sum_sdiff hu,sum_sdiff hu] at hh

theorem Balanced.join (hu : U ⊆ T) (h : Balanced X U) (h' : Balanced X (T \ U)) :
    Balanced X T := by
  refine ⟨X.ordinary_join hu h.1 h'.1,h.2.join (filter_subset_filter _ hu) ?_⟩
  have he : (T \ U).filter C.Ordinary = T.filter C.Ordinary \ U.filter C.Ordinary := by
    ext x
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [← he]
  exact h'.2

end
end Poly.Layout.EarPay
