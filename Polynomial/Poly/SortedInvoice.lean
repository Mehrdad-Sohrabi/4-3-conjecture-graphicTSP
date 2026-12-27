import Poly.SortedReady
import Poly.WeaveRounding

/-! # The remaining local estimates on the distribution used by the machine -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
open Poly.Weave Poly.Kernel

def Remainder (d : Record) (X : Wiring C.packing G) (r : C.Piece) (w : Solution)
    (v : Fin n) (k : C.Piece) (b : ℝ) :=
  let l := Outer.joint (recipe (job d C r) w).1
  Earns G (fiber k) v X.level (fun i =>
    Hybrid.shared ((graphInput G,d),v.val) w (Hybrid.state l i)) (weight l)
    (Weave.station (graphInput G,d) w (name d C k)) b

def Funding (d : Record) (X : Wiring C.packing G) (r : C.Piece) (w : Solution) (v : Fin n) :=
  ∃ f : C.Piece → ℝ, (∀ k, Leaves d C w r k → Remainder d X r w v k (f k)) ∧
    ∑ k ∈ univ.filter (Leaves d C w r), f k ≤ ∑ k ∈ univ.filter (Leaves d C w r), limit r k

def Funded (C : Cover G) (d : Record) : Prop :=
  ∃ r : C.Piece,
  let w := layout (job d C r)
  ∀ X : Wiring C.packing G, Written d C X w → Normal X r →
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ →
    (∀ k, Leaves d C w r k → Mandate.Remaining X r k) →
    ∀ v : Fin n, C.owner v = r → Funding d X r w v

theorem Funded.of_resolved (hs : Resolved C d) : Funded C d := by
  obtain ⟨r,hr⟩ := hs
  exact ⟨r,fun X _ _ _ _ v _ => ⟨limit r,fun k hk => (hr k hk).elim,le_rfl⟩⟩

theorem balanced {f : C.Piece → ℝ}
    (hf : ∑ k ∈ univ.filter (Leaves d C w r), f k ≤ ∑ k ∈ univ.filter (Leaves d C w r), limit r k) :
    ∑ k, (if Leaves d C w r k then f k else limit r k) ≤
      4 * ((n : ℝ) - 1) + 2 * C.defect := by
  apply le_trans _ (total_limit r)
  rw [← sum_filter_add_sum_filter_not univ (Leaves d C w r),
    ← sum_filter_add_sum_filter_not univ (Leaves d C w r) (limit r)]
  refine add_le_add ?_ (le_of_eq (sum_congr rfl fun i hi => ite_eq_right (mem_filter.mp hi).2))
  exact (sum_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).2).le.trans hf

end Poly.Layout.Physical
