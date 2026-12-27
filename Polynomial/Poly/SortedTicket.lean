import Poly.SortedBatch

/-! # Every physical ticket names an actual label in the same local order -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}

theorem ticket_spec (h : Recorded d C) (hw : Written d C X w) (r : C.Piece) :
    ∃ P, Outer.Requests (encoding h hw) (tickets (graphInput G,d) w (name d C r)) P ∧
      ∀ k, Mandate.Emits (tape h hw) (fiber k) (row (fibers d) (name d C k))
        (physicalRanks d w) (decide (k = r)) P := by
  let D := tape h hw
  let H := graph (graphInput G,d) w.1
  let u := physicalRanks d w
  let R := batch H d u (name d C r)
  let U (v : Fin n) := univ.filter fun e => D.pos e ∈ row R v.val
  have he : H.verts.length = n := by unfold H;rw [D.verts];simp
  have hy (v : Fin n) : D.Lists (row R v.val) (U v) := by
    intro j
    constructor
    · intro hj
      have hp : j ∈ Outer.indices H := by
        unfold R at hj
        rw [batch,he,row_range] at hj
        exact (List.mem_filter.mp hj).1
      obtain ⟨e,rfl⟩ := (D.positions _).mp hp
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    rintro ⟨e,he',rfl⟩
    exact (mem_filter.mp he').2
  obtain ⟨P,hP,_⟩ := D.registers hy
  refine ⟨P,⟨fun v => hP v⟩,?_⟩
  intro k v hv
  have hv' : C.owner v = k := mem_fiber.mp hv
  have hk : (name d C k == name d C r) = decide (k = r) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,(name_inj h).eq_iff]
  have hq := hP v
  unfold R at hq
  rw [Mandate.requests,he,row_range,batch,he,row_range,site,← name_owner h,hv',hk] at hq
  exact hq

end Poly.Layout.Physical
