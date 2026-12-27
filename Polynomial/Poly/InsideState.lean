import Poly.InsideOmit

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Accounts Gap.Circle

theorem three_inputs (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (W : Wheel G k) (hs : (X.activeSet W).card = 3) (v : Fin n) :
    ∃ (a b c : ↥(fiber k)) (s : Idx l → Fin 3),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3) ∧
      ∀ i, ∀ y ∈ fiber k, Even (threeNeed
        (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
        (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val) := by
  let B := (encoding h hw).row l
  have hb : Accounts.Law X.a X.b (weight l) B := (order_independent X).symm.law hz.accounts
  have he : Equipped (X.requestAt k) (fiber k) (weight l) B := by
    constructor
    · intro i y hy
      rw [← hi y hy]
      exact hz.hits i y
    intro y hy
    rw [← hi y hy]
    exact hz.frequencies y
  have hp (i : Idx l) : 0 < weight l i := by
    have h₁ := hz.bitLaw.valid.positive _ (l.cells.get_mem i)
    have h₂ := hz.bitLaw.valid.den_pos
    unfold weight
    positivity
  obtain ⟨x,y,z,hx,hy,hh⟩ := ordered_triple hs
  have ha := X.mark_law W he (x:=x) (by rw [hh];simp)
  have hy' := X.mark_law W he (x:=y) (by rw [hh];simp)
  have hc := X.mark_law W he (x:=z) (by rw [hh];simp)
  obtain ⟨hsat,hm⟩ := three_saturated hp hb.prob ha hy' hc
    (fun i => X.trichotomy W (B i) (hb.even i) hh hx hy)
  refine ⟨W.atPos x,W.atPos y,W.atPos z,(fun i => omitted (X.mark W (B i) x) (X.mark W (B i) y)),W.atPos.injective.ne hx.ne,
    W.atPos.injective.ne (hx.trans hy).ne,W.atPos.injective.ne hy.ne,hm,?_⟩
  intro i t ht
  have ht' : Tracks X (fun e => B i (.inr e)) (rowAt G d w v l i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hm' := ht'.marked (B:=B i) (fun _ => rfl) t ht (hb.even i t)
  refine Nat.even_add.mpr (Iff.trans ?_ (Nat.even_add.mp hm'))
  rw [← Nat.not_odd_iff_even,← Nat.not_odd_iff_even]
  exact not_congr (wheel_flags W hx hy hh (B i) (hb.even i) (hsat i) t ht)

end Poly.Layout.Physical
