import Poly.WeaveComplete

/-! # Deriving the terminal state from the registered gate

On the simultaneous outer law, the two-state interior table can be used
without separately supplying a state, a distribution on states, or a
proof about the selected border parity.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Gap.Ear Gap.Contraction Gap.Labelled
variable {M : SimpleGraph (Fin n)} {X : Wiring M G} {k : Member M}
  {D : ↥X.labels → Bool} {B : X.Wire → Bool}
open Gap.Accounts Gap.Missing Gap.Circle.Stem Poly.Coupling.Physical
variable {d : Border} {u : Station}

theorem Tracks.count_at (hx : Tracks X D d) (v : Fin n) :
    exitsAt d v.val =
      ∑ e : ↥X.labels, if D e = true ∧ (X.start e = v ∨ X.stop e = v) then 1 else 0 := by
  have he (l : Border) :
      exitsAt l v.val = (l.filter fun z => decide (z.1 = v.val ∨ z.2 = v.val)).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold exitsAt at *
      by_cases h : a.1 = v.val ∨ a.2 = v.val <;> simp [h,ih,add_comm]
  rw [he,hx.2]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj]

theorem Tracks.marked (hx : Tracks X D d) (hb : ∀ e, B (.inr e) = D e)
    (v : Fin n) (hv : v ∈ fiber k)
    (he : Even (Gap.Source.chosen X.a X.b B v)) :
    Even (Accounts.marks X.a X.b (fiber k) B v + exitsAt d v.val) := by
  rw [hx.count_at]
  convert he using 1
  simp only [Gap.Source.chosen,Accounts.marks,Missing.inner,inc,filter_filter,card_filter,
    Fintype.sum_sum_type]
  have hz (e : ↥X.labels) : ¬(X.a (.inr e) ∈ fiber k ∧ X.b (.inr e) ∈ fiber k) :=
    fun h => X.unequal e ((mem_fiber.mp h.1).trans (mem_fiber.mp h.2).symm)
  simp only [hz,and_false,false_and,ite_false,sum_const_zero,add_zero]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun e _ => ?_
    have ha : part M (X.a (.inl e)) = part M (X.b (.inl e)) := (internal.mp e.property.1).2
    have hk := mem_fiber.mp hv
    simp only [mem_fiber]
    split_ifs <;> grind
  refine sum_congr rfl fun e _ => ?_
  simp only [hb,Wiring.a,Wiring.b,Sum.elim_inr,and_comm]

theorem Tracks.gated (hx : Tracks X D d) (hb : ∀ e, B (.inr e) = D e)
    (he : ∀ v, Even (Gap.Source.chosen X.a X.b B v))
    {a b : Fin n} (ha : u.1.2.1 = a.val) (hd : u.1.2.2.1 = b.val)
    (hne : a ≠ b)
    (hn : ∀ v ∈ fiber k, v ≠ a → v ≠ b →
      ¬ Safe X.a X.b v (fun e => decide (e ∈ X.insideAt k v)))
    (v : Fin n) (hv : v ∈ fiber k) :
    Even (twoNeed u (flag (X.insideAt k a) B) v.val + exitsAt d v.val) := by
  have hp := hx.marked hb v hv (he v)
  have hq := Accounts.parity_two (B:=B) (fun e => (X.physical e).ne) he hne hn v
  apply Nat.even_add.mpr
  refine Iff.trans ?_ (Nat.even_add.mp hp)
  rw [← Nat.not_odd_iff_even,← Nat.not_odd_iff_even,hq]
  apply not_congr
  simp only [twoNeed,terminals,Coupling.Multi.deficit,ha,hd,Fin.val_inj]
  simp only [Wiring.insideAt]
  cases flag (Missing.inner X.a X.b (fiber k) a) B
  · simp
  by_cases h₁ : a = v
  · subst v
    simp [Ne.symm hne]
  by_cases h₂ : b = v
  · subst v
    simp [hne]
  simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]

end Poly.Weave
