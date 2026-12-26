import Gap.JoinFull
import Gap.EarSproutTriple
import Gap.Reduction

/-! # From local estimates on an augmented layer decomposition to the sharp bound -/
noncomputable section
namespace Gap.Ear.Wiring
open Slots Finset Links Labelled Accounts Contraction Missing Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k r : C.Piece}


def CubicRule (X : Wiring C.packing G) (k : C.Piece) : Prop :=
  ∀ {p q : ↥(fiber k)} {i j : X.Wire}, C.RingMember k → ¬ C.Exceptional k →
    X.EffectiveCorners k → X.Down k → X.outs k = {i,j} → X.a i = p.val →
    X.a j = q.val → p ≠ q → (neigh (inside k) p).card = 3 →
    (neigh (inside k) q).card = 3 → X.Away k (C.owner (X.b i)) (C.owner (X.b j)) →
    X.Accountable k ∅ (base k)

lemma cubic_pair (h : X.CubicRule k) (hd : X.Down k) (hl : X.LinkedExits k)
    (hr : C.RingMember k) (hx : ¬ C.Exceptional k) (ha : X.EffectiveCorners k)
    (hc : X.CubicPair k) : X.MixRate k ∅ (base k) := by
  obtain ⟨i,j,hij,hout⟩ := card_eq_two.mp hc.1
  have hi : i ∈ X.outs k := by simp [hout]
  have hj : j ∈ X.outs k := by simp [hout]
  let p : ↥(fiber k) := ⟨X.a i,(mem_filter.mp hi).2.1⟩
  let q : ↥(fiber k) := ⟨X.a j,(mem_filter.mp hj).2.1⟩
  have hne : p ≠ q := fun he => hij (hc.2.1 hi hj (congrArg Subtype.val he))
  exact (h hr hx ha hd hout rfl rfl hne
    ((X.vertex_measure k Subset.rfl p).trans (hc.2.2 i hi))
    ((X.vertex_measure k Subset.rfl q).trans (hc.2.2 j hj)) (hl _ hi _ hj)).mix

def Admissible (X : Wiring C.packing G) (k : C.Piece) : Prop :=
  (X.GoodAt k ∧ (¬Contraction.Plain k → (X.outs k).card = 2 → X.Through k ∨ X.Separate k)) ∨
  X.ProtectedTriple k

theorem local_to_global (hg : TwoConnected G) (h₀ : X.outs r = ∅)
    (ha : X.ForestActive) (hl : ∀ k, X.LinkedExits k)
    {S : Finset C.Piece} (hs : S ⊆ ({r} : Finset C.Piece)ᶜ) (hp : X.Paid S)
    (ht : ∀ k ∉ S, k ≠ r → X.Admissible k)
    (hc : ∀ k, X.CubicRule k)
    (htr : ∀ k, X.ProtectedTriple k → X.MixRate k ∅ (base k + 2 * C.allowance k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  have heq : ∑ k : C.Piece, C.allowance k = C.defect := by
    convert C.total_allowance using 2
    ext x; simp
  rw [← heq]
  obtain ⟨v,hv⟩ := Contraction.onto C.packing r
  refine X.combine_mix r hp (fun hm => mem_compl.mp (hs hm) (mem_singleton_self _)) v
    C.allowance ?_
  intro k hk
  by_cases he : k = r
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact mix_root ha h₀ v (mem_fiber.mpr hv)
  rw [ite_eq_right he,ite_eq_right he,sub_zero]
  rcases ht k hk he with ⟨hg',hp'⟩|h
  · exact full_rate hg' hg ha (hl k) hp'
      (fun hr hx _ => cubic_pair (hc k) hg'.1 (hl k) hr hx)
  exact htr k h

end Gap.Ear.Wiring
