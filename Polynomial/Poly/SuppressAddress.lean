import Poly.Suppress
/-! # The map of physical edge labels through one suppression -/

namespace Poly.Suppress
open GraphicTSP Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source
open Cut Finset

variable {G : MGraph} {T : Ids} {v i : ℕ}

theorem avoiding (h : G.WF) (v : ℕ) :
    away G v = (ids G).filter (fun i => !(cross G [v] i)) := by
  apply List.filter_congr
  intro i hi
  have hn := (listed_ends h hi).2.2
  by_cases he : (G.endsN i).1 = v <;> by_cases he' : (G.endsN i).2 = v <;>
    simp [cross,he,he']; grind

theorem inner_empty (h : G.WF) (v : ℕ) : localIds G [v] true = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hi,hh⟩ := List.mem_filter.mp hi
  have hn := (listed_ends h hi).2.2
  simp at hh
  grind

theorem from_true (hw : G.WF) (hi : i ∈ cuts G [v]) : pin G [v] true i = v := by
  have hp := pins_ok (b:=true) (S:=[v]) hw (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact by simpa using (in_U.mp hp).2

namespace Smooth
variable (s : Smooth G T v)
include s

theorem front_one : front G [v] = 1 := by simp [front,s.pair]

theorem num_edges (hw : G.WF) : (erase G v).edges.length + 1 = G.edges.length := by
  have hh := List.length_eq_countP_add_countP (l:=ids G) (cross G [v])
  have hc : (cuts G [v]).length = 2 := beq_iff_eq.mp s.pair
  simp only [List.countP_eq_length_filter,Bool.not_eq_true,Bool.decide_eq_false] at hh
  have hs : G.edges.length = (cuts G [v]).length + (away G v).length := by
    rw [avoiding hw]
    simpa [ids,cuts] using hh
  rw [erase,child_edges,s.front_one]
  change 1 + (away G v).length + 1 = _
  omega

theorem address_lt (hw : G.WF) (hi : i < G.edges.length) :
    address G v i < (erase G v).edges.length := by
  rw [erase,child_edges,s.front_one,address]
  split
  · omega
  next h =>
    have hh : i ∈ away G v := by
      rw [avoiding hw]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [h]⟩
    exact Nat.add_lt_add_left (List.idxOf_lt_length_of_mem hh) _

theorem blend_eq (hw : G.WF) (x : List Bool) :
    Bits.read ((ids G).map (address G v)) x = blend G [v] [bit 0 x] x := by
  unfold blend op wire Bits.read
  dsimp only
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hr : (child G [v] true).edges.length = 1 := by
    simp [child_edges,s.front_one,inner_empty hw]
  by_cases h : cross G [v] i
  · simp [source,h,s.pair,address,bit]
  have hh := List.mem_filter.mp (show i ∈ away G v by
    rw [avoiding hw]
    exact List.mem_filter.mpr ⟨hi,by simp [h]⟩)
  have he := (Bool.and_eq_true_iff.mp hh.2).1
  rw [beq_iff_eq] at he
  simp only [Function.comp_apply,source,h,ite_false,he,Bool.false_eq_true,
    hr,s.front_one,address,away]
  simp [List.getD_eq_getElem?_getD,Nat.one_add]

end Smooth
end Poly.Suppress
