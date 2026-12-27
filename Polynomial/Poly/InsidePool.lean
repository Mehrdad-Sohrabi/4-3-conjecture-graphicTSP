import Poly.InsidePay

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

theorem internal_due_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (hd : InternalDue X r k) :
    InnerEarns d X w v l k (limit r k) := by
  obtain ⟨m,hd,hc⟩ := hd
  apply InnerEarns.mono (internal_rows h hw hm hv hz hi hd)
  apply le_trans (internal_price hv m)
  have he := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add] at he
  unfold internalPrice
  linarith

def InternalPool (d : Record) (X : Wiring C.packing G) (w : Solution) (r : C.Piece) :=
  ∃ m : C.Piece → ℕ, (∀ k, Leaves d C w r k → InternalLevel X k (m k)) ∧
    ∑ k ∈ univ.filter (Leaves d C w r), internalDemand X r k ≤
      ∑ k ∈ univ.filter (Leaves d C w r), (C.allowance k + m k)

theorem pool_of_individual (hp : ∀ k, Leaves d C w r k → InternalDue X r k) :
    InternalPool d X w r := by
  choose! m hm ht using hp
  exact ⟨m,hm,sum_le_sum (fun k hk => ht k (mem_filter.mp hk).2)⟩

theorem internal_pool_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ k, Leaves d C w r k → ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hp : InternalPool d X w r) :
    ∃ f : C.Piece → ℝ, (∀ k, Leaves d C w r k → InnerEarns d X w v l k (f k)) ∧
      ∑ k ∈ univ.filter (Leaves d C w r), f k ≤ ∑ k ∈ univ.filter (Leaves d C w r), limit r k := by
  obtain ⟨m,hm',hc⟩ := hp
  refine ⟨fun k => internalPrice X r k (m k), fun k hk =>
    InnerEarns.mono (internal_rows h hw hm hv hz (hi k hk) (hm' k hk)) (internal_price hv _),?_⟩
  have hn := Nat.cast_le (α:=ℝ) |>.mpr hc
  simp only [Nat.cast_sum,Nat.cast_add,sum_add_distrib] at hn
  simp only [internalPrice,sum_add_distrib,← mul_sum,sum_sub_distrib]
  linarith

end Poly.Layout.Physical
