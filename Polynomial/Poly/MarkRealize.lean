import Poly.MarkMeans
import Poly.WeaveRate
import Poly.WeaveLaw

/-! # Payment from internal gate states and actual physical exits -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Poly.Weave


open Poly.Coupling.Physical Gap.Assembly
variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
  {u : Station} {r : I → Common} {v : Fin n} {rank : Fin n → ℕ}

def OffersState (u : Station) (k : C.Piece) (m : Piece ↥(fiber k)) :=
  ∃ (T : ℕ → ℕ) (y : List ℕ), y ∈ tables u ∧ Accept u.1.1 (fun _ : Unit => T) ((),y) ∧
    (∀ a : ↥(fiber k), Even (T a.val.val + Gap.deg m a)) ∧ (y.sum : ℝ) ≤ Gap.length m

theorem internal_earns (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hr : ∀ i, Permitted M (fiber k) v rank (r i) u)
    (hw : Gap.Accounts.Law X.a X.b p B) (he : X.Outlet k)
    (hs : ∃ m : I → Piece ↥(fiber k), (∀ i, X.InternalState k (B i) (m i)) ∧
      (∀ i, OffersState u k (m i)) ∧
      (∑ i, p i * (3 * Gap.length (m i))) ≤ c - externalBound X k) :
    Earns M (fiber k) v rank r p u c := by
  obtain ⟨m,hm,ho,hc⟩ := hs
  choose T y hy ha hd hl using ho
  have hn : (univ : Finset I).Nonempty := by
    have hp := hw.prob
    by_contra! hh
    simp [hh] at hp
  obtain ⟨j,_⟩ := hn
  have ho := external_mean hx (hr j).room.sites hw he
  refine ⟨fun i => 3 * (((y i).sum : ℝ) + (pay (r i) u).length),?_,?_⟩
  · intro i
    refine (hr i).terminal (T:=fun _ : Unit => T i) (w:=((),y i)) (ha i) (hy i) ?_
    intro a h
    have ht := Nat.even_add.mp (hd i ⟨a,h⟩)
    have hb := Nat.even_add.mp ((hm i).parity ⟨a,h⟩)
    have hh := Nat.even_add.mp ((hx i).marked (B:=B i) (fun _ => rfl) a h (hw.even i a))
    exact Nat.even_add.mpr (ht.trans (hb.trans hh))
  simp only [mul_add,sum_add_distrib]
  refine (add_le_add (le_trans ?_ hc) ho).trans (by linarith)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hl i) (by norm_num)) (hw.pos i)

theorem terminal_earns (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hr : ∀ i, Permitted M (fiber k) v rank (r i) u)
    (hw : Gap.Accounts.Law X.a X.b p B) (he : X.Outlet k)
    (ht : Terminal X k c) (hq : Equipped (X.requestAt k) (fiber k) p B)
    (ho : ∀ i m, X.InternalState k (B i) m → OffersState u k m) :
    Earns M (fiber k) v rank r p u c := by
  obtain ⟨m,hm,hc⟩ := terminal_states ht (hw.restrict _) hq
  exact internal_earns hx hr hw he ⟨m,hm,fun i => ho i _ (hm i),hc⟩

end
end Poly.Layout.Mandate
