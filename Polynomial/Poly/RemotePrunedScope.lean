import Poly.ScopeLaw
import Poly.PruneJointSpec

/-! Local guarantees on an untouched piece. If two of its exits
meet at a cubic vertex, all three incidences there are external.
This lets us recover the positive-support saturation argument. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Weave.Hybrid Poly.Coupling.Stack Poly.Coupling.Stack.Bits

variable {p : Coupling.Law (List Bool)} {f : List Bool → List Bool}
    {h : Recorded d C} {hw : Written d C X w} {ho : Downward X} {hL : Oriented h hw r S L}

variable {D : List ℕ} {Q : Rows}

section
variable {X D I : Type} [DecidableEq X] [Fintype D] [Fintype I]
    {a b : D → X} {w : I → ℝ} {C : I → D → Bool}

private theorem local_saturated (hp : ∀ i, 0 < w i) (hu : ∑ i, w i = 1)
    (he : ∀ j x, Even ((inc a b x).filter fun e => C j e).card) (i : I) (hi : 0 < w i) (x : X)
    (hx : (inc a b x).card = 3)
    (hm : ∀ e ∈ inc a b x, (∑ j, if C j e then w j else 0) = 2/3) :
    ((inc a b x).filter fun e => C i e).card = 2 := by
  let T (j : I) := (inc a b x).filter fun e => C j e
  have hb (j : I) (_ : j ∈ univ) : w j * (T j).card ≤ w j * (2:ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (hp j).le
    have hn : (T j).card ≤ 3 := (card_filter_le _ _).trans hx.le
    have he : Even (T j).card := he j x
    rw [Nat.even_iff] at he
    exact_mod_cast (show (T j).card ≤ 2 by omega)
  have hm : ∑ j, w j * (T j).card = ∑ j, w j * (2:ℝ) := by
    have hc (j) : w j * (T j).card = ∑ e ∈ inc a b x, if C j e then w j else 0 := by
      simp [← sum_filter,T,mul_comm]
    simp_rw [hc]
    rw [sum_comm,← sum_mul,hu]
    rw [sum_congr rfl hm]
    simp [hx]
    norm_num
  have h' := mul_left_cancel₀ hi.ne' ((sum_eq_sum_iff_of_le hb).mp hm i (mem_univ _))
  exact_mod_cast h'

end


private theorem all_exterior (hv : (inc X.a X.b v).card = 3) {U : Finset X.Wire}
    (hu : U ⊆ inc X.a X.b v) (hu' : U ⊆ X.outs k) (h₂ : 2 ≤ U.card)
    (e : X.Wire) (he : e ∈ inc X.a X.b v) : C.owner (X.a e) ≠ C.owner (X.b e) := by
  intro hh
  let q := C.owner (X.a e)
  have ha : X.a e ∈ fiber q := mem_fiber.mpr rfl
  have hb : X.b e ∈ fiber q := mem_fiber.mpr hh.symm
  have hm : v ∈ fiber q :=
    (mem_filter.mp he).2.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  have hn : ¬ Plain q := fun h => (X.physical e).ne (h _ _ (mem_fiber.mp ha) (mem_fiber.mp hb))
  have hd : Disjoint U (X.insideAt q v) := by
    refine disjoint_left.mpr ?_
    intro d hd hd'
    obtain ⟨_,hl,hr⟩ := mem_filter.mp (hu' hd)
    obtain ⟨_,hl',hr'⟩ := mem_filter.mp hd'
    exact hr (mem_fiber.mpr ((mem_fiber.mp hr').trans
      ((mem_fiber.mp hl').symm.trans (mem_fiber.mp hl))))
  have hc := card_le_card (union_subset hu
    (show X.insideAt q v ⊆ inc X.a X.b v from filter_subset _ _))
  rw [card_union_of_disjoint hd,hv] at hc
  have hd' := X.degree_range q hn v hm
  omega

theorem pruned_scoped (hz : Outer.Pruned.Spec (encoding h hw) D P p)
    (ha : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hk : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) ≠ k) :
    Scoped h hw P p k := by
  let B := (encoding h hw).row p
  have he : ∀ i v, Even ((inc X.a X.b v).filter fun e => B i e).card := by
    intro i v
    rw [← (order_independent X).at_site]
    exact hz.even _ _
  refine ⟨hz.valid,⟨fun i => (hz.positive i).le,hz.unit,he,?_,?_⟩,hz.hits,hz.frequencies⟩
  · intro e hh
    apply hz.marginal
    intro hd
    rcases hh with h₁|h₂|h₃
    · exact hk e hd (mem_fiber.mp h₁)
    · exact hk e hd ((ha e hd).trans (mem_fiber.mp h₂))
    exact h₃ (ha e hd)
  intro i v hv U hu hu' h₂
  have hf := local_saturated hz.positive hz.unit he i (hz.positive i) v hv
    (fun e he => hz.marginal _ (fun hd => all_exterior hv hu hu' h₂ e he (ha e hd)))
  change ∃ e ∈ U, B i e = true
  by_contra! hn
  let A := (inc X.a X.b v).filter fun e => B i e = true
  have hh : Disjoint U A := disjoint_left.mpr fun e h h' => by
    have := (mem_filter.mp h').2
    simp [hn e h] at this
  have hc := card_le_card (union_subset hu (show A ⊆ inc X.a X.b v from filter_subset _ _))
  rw [card_union_of_disjoint hh,hv,show A.card = 2 from hf] at hc
  omega

end Poly.Layout.Physical.Remote
