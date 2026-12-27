import Poly.OuterMachine

/-! # Correctness and size of projection to original edge positions -/
namespace Poly.Outer
open GraphicTSP GraphicTSP.Matching GraphicTSP.TwoThirds Finset
open Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits Poly.Matching.Graph
variable {p : Law Bits.Vector} {G : MGraph} {x : Bits.Vector}

theorem original (G : MGraph) (x : Bits.Vector) (e : G.Edge) :
    G.bits (Bits.read (indices G) x) e = (inflate G).bits x (origEdge G e) := by
  simp [MGraph.bits,Bits.read,indices,List.getD_eq_getElem?_getD,e.isLt]

theorem preserve (h : BitLaw p (inflate G).edges.length) :
    BitLaw (project G p) G.edges.length := by
  refine ⟨h.valid.map _,?_,?_⟩
  · intro z hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    simp [Bits.read,indices]
  intro i hi
  have ht := h.marg i (origEdge G ⟨i,hi⟩).isLt
  rw [← ht,project,Law.prob_mean,Law.mean_map,Law.prob_mean]
  refine p.mean_congr (fun z _ => ?_)
  have he : bit i (Bits.read (indices G) z.value) = bit i z.value :=
    original G _ ⟨i,hi⟩
  rw [he]

theorem project_even (hg : G.WF) (hn : G.NoBridge)
    (hx : ∀ v ∈ (inflate G).verts,
      (inflate G).degOf ((inflate G).ind ((inflate G).bits x)) v = 2) :
    G.IsEvenSet (G.bits (Bits.read (indices G) x)) := by
  have hh : ∀ v ∈ G.verts, G.deg v ≠ 1 := fun v _ => deg_ne_one hg hn v
  have he (v) (hv : v ∈ (inflate G).verts) :
      Even (degIn (inflate G) (fun e => (inflate G).bits x e = true) v) := by
    rw [← TJoin.degOf_ind_eq_degIn,hx v hv]
    decide
  intro v _
  rw [TJoin.degOf_ind_eq_degIn,funext (original G x)]
  exact even_restrict hg hh he

theorem size (hg : G.WF) (hn : G.NoBridge) :
    (inflate G).edges.length = 3 * G.edges.length := by
  have hh : ∀ v ∈ G.verts, G.deg v ≠ 1 := fun v _ => deg_ne_one hg hn v
  have hw := inflate_wf hg hh
  have hc := inflate_isCubic hg hh
  have he := sum_degIn_verts hw (fun _ => True)
  rw [sum_congr rfl fun v hv => (degIn_true v).trans
    (hc v (List.mem_toFinset.mp hv)),sum_const,smul_eq_mul,
    List.toFinset_card_of_nodup hw.nodup] at he
  have hv : (inflate G).verts.length = 2 * G.edges.length := by
    rw [show (inflate G).verts = ports G by rfl,ports_eq_range,List.length_range]
  rw [hv] at he
  simp only [filter_true,card_univ,Fintype.card_fin] at he
  omega

end Poly.Outer
