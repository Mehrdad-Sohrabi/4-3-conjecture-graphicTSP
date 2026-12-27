import Poly.SortedTicket
import Poly.MarkSingle

/-! # From simultaneous local price offers to a polynomial list of tours -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}

def Offer (X : Wiring C.packing G) (r k : C.Piece) (c : ℝ) :=
  (∃ v, fiber k = {v} ∧ Mandate.PointTarget X.a X.b v (decide (k = r)) c) ∨
  (Gap.Separation.Nonseparable (Missing.induced X.a X.b (fiber k)) ∧
    Mandate.Target X.a X.b (fiber k) (decide (k = r)) c)

theorem received (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    {k : C.Piece} {c : ℝ} {P : Fin n → Finset X.Wire} (ht : Offer X r k c)
    (hp : Mandate.Emits (tape h hw) (fiber k) (row (fibers d) (name d C k))
        (physicalRanks d w) (decide (k = r)) P) :
    Mandate.Certified G X.a X.b (fiber k) X.level (decide (k = r)) c P := by
  have hf := fits h hw ho k
  rcases ht with ⟨v,hv,ht⟩|⟨hn,ht⟩
  · rw [hv] at hf hp ⊢
    exact (tape h hw).point_rule hf X.physical ht hp
  exact (tape h hw).local_rule hf X.physical hn ht hp

def Offered (X : Wiring C.packing G) (r : C.Piece) :=
  ∃ price : C.Piece → ℝ, (∀ k, Offer X r k (price k)) ∧
    ∑ k, price k ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect

theorem payable (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hx : Offered X r) :
    Bounds C (switched (ofSimpleGraph G) (compile d (plainScript (job d C r) w))) := by
  obtain ⟨price,ht,hc⟩ := hx
  obtain ⟨P,hP,hp⟩ := ticket_spec h hw r
  have ha := fun k => received h hw ho (ht k) (hp k)
  have hb : Bundle P X.a X.b := by
    intro v hv
    exact ((ha (C.owner v)).1 v (mem_fiber.mpr rfl) hv).2
  choose v _ hr using fun k => (ha k).2
  refine paid (s:=plainScript (job d C r) w) h (encoding h hw) (fun _ => rfl) hP hb
    (v:=v r) (roots:=fun k => if decide (k = r) then {v k} else ∅) ?_ ?_ hc
  · intro k
    by_cases hk : k = r <;> simp [hk]
  intro k
  simp only [Mode,plainScript,List.not_mem_nil,ite_false]
  intro I hi p B
  exact hr k p B

theorem ordered_bound (h : Recorded d C) (hw : Written d C X (layout (job d C r))) (ho : Downward X)
    (hx : Offered X r) : Bounds C (ordered (graphInput G,d)) := by
  refine more (payable h hw ho hx) ?_
  intro y hy
  unfold ordered Outer.Direct.choices
  simp only [mgraphOfInput_graphInput]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,name_mem h r,rfl⟩,rfl⟩,hy⟩

end Poly.Layout.Physical
