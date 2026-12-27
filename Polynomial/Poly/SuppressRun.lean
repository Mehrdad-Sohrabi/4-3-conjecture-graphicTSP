import Poly.SuppressParity

/-! # Recovering all edge positions and projecting entire factors -/
namespace Poly.Suppress
open GraphicTSP Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source Cut

structure Trace (G : MGraph) (a : State) : Prop where
  wf : a.1.WF
  width : a.2.length = G.edges.length
  address : ∀ i ∈ a.2, i < a.1.edges.length
  card : a.1.card ≤ G.card
  diff : G.edges.length + a.1.card = a.1.edges.length + G.card
  rank : ∀ z, z.length = a.1.edges.length →
    rankSum G (Bits.read a.2 z) + a.1.card = rankSum a.1 z + G.card
  parity : ∀ z, z.length = a.1.edges.length → ∀ i,
    degree G (Bits.read a.2 z) i % 2 = degree a.1 z i % 2

variable {G H : MGraph} {T r : Ids} {v : ℕ}

theorem read_ids (G : MGraph) (x : List Bool) (hx : x.length = G.edges.length) :
    Bits.read (ids G) x = x := by
  apply List.ext_getElem
  · simp [Bits.read,ids,hx]
  intro i _ hi
  simp [Bits.read,ids,List.getElem?_eq_getElem hi]

theorem read_address (hr : ∀ i ∈ r, i < G.edges.length) (v : ℕ) (x : List Bool) :
    Bits.read (r.map (address G v)) x = Bits.read r (restore G v x) := by
  simp only [restore,Bits.read,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [List.getD_eq_getElem?_getD,ids,hr i hi]

theorem start (hw : G.WF) : Trace G (G,ids G) := by
  refine ⟨hw,List.length_range,fun _ hi => List.mem_range.mp hi,le_rfl,rfl,?_,?_⟩
  · intro z hz
    rw [read_ids G z hz]
  intro z hz i
  rw [read_ids G z hz]

theorem Trace.erase_one (h : Trace G (H,r)) (s : Smooth H T v) :
    Trace G (erase H v,r.map (Suppress.address H v)) := by
  have hc := s.card h.wf
  have he := s.num_edges h.wf
  have hr : ∀ z, (restore H v z).length = H.edges.length := by simp [restore,Bits.read,ids]
  refine ⟨s.good h.wf,by simp only [List.length_map]; exact h.width,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact s.address_lt h.wf (h.address _ hj)
  · exact (Nat.le_succ _).trans (hc.le.trans h.card)
  · have ht : G.edges.length + H.card = H.edges.length + G.card := h.diff
    dsimp only
    omega
  · intro z _
    have hh := h.rank _ (hr z)
    have hk := s.rank h.wf z
    dsimp only at hh ⊢
    rw [read_address (G:=H) (r:=r) h.address]
    omega
  intro z _ i
  rw [read_address (G:=H) (r:=r) h.address]
  exact (h.parity _ (hr z) i).trans (s.parity h.wf z i)

theorem Trace.advance {a : State} (h : Trace G a) (T : Ids) : Trace G (next T a) := by
  by_cases hn : candidates a.1 T = []
  · simpa [next,hn] using h
  simp only [next,List.isEmpty_iff,hn,ite_false]
  exact h.erase_one (picked hn)

theorem run_trace (hw : G.WF) (T : Ids) (n : ℕ) : Trace G (run G T n) := by
  induction n with
  | zero => exact start hw
  | succ n ih =>
    rw [run,Function.iterate_succ_apply']
    exact ih.advance _

theorem trace (hw : G.WF) (T : Ids) : Trace G (reduce (G,T)) :=
  run_trace hw T _

end Poly.Suppress
