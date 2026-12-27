import Poly.MatchGraph

/-! # Dual certification of the weighted calls -/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching Finset
variable {G : MGraph} (hG : G.WF)

def blossom (G : MGraph) (w : G.Edge → ℕ) : Finset G.Edge :=
  univ.filter fun e : G.Edge => (edmondsAlg (G,List.ofFn w)).getD e.val false = true

def prices (G : MGraph) (π : Cert) : Dual G.Edge :=
  π.map fun p => (rowOf G p.1,p.2)

theorem load_eq (π : Cert) (e : G.Edge) :
    Poly.Matching.load (prices G π) e = GraphicTSP.Matching.load G π e := by
  simp [prices,Poly.Matching.load,GraphicTSP.Matching.load,rowOf,Function.comp_def]

theorem mem_blossom (w : G.Edge → ℕ) (e : G.Edge) :
    e ∈ blossom G w ↔ G.edgeSet (edmondsAlg (G,List.ofFn w)) e := by
  simp [blossom,MGraph.edgeSet]

theorem costs_eq (w : G.Edge → ℕ) (e : G.Edge) : (List.ofFn w).getD e.val 0 = w e := by
  simp [List.getD,e.isLt]

theorem blossom_weight (w : G.Edge → ℕ) :
    score w (bit (blossom G w)) =
      (G.weight (List.ofFn w) (G.edgeSet (edmondsAlg (G,List.ofFn w))) : ℚ) := by
  classical
  rw [weight_cast, sum_filter,score]
  exact sum_congr rfl fun e _ => by
    by_cases h : e ∈ blossom G w
    · simp [bit,h,(mem_blossom _ _).mp h]
    simp [bit,h,mt (mem_blossom _ _).mpr h]

include hG

theorem certified (hpm : ∃ M, IsPerfectMatching G M) (w : G.Edge → ℕ) :
    Perfect (H hG) (blossom G w) ∧ ∃ π, Certificate (H hG) w (blossom G w) π := by
  obtain ⟨π,hπ⟩ := edmondsAlg_spec hG (c:=List.ofFn w) (by simp) hpm
  refine ⟨(perfect_iff hG _).mpr ?_,prices G π,?_,?_,?_⟩
  · have he : (fun e => e ∈ blossom G w) = G.edgeSet (edmondsAlg (G,List.ofFn w)) :=
      funext fun e => propext (mem_blossom w e)
    rw [he]
    exact hπ.1
  · intro p hp
    obtain ⟨⟨S,q⟩,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hs,hpos⟩ := hπ.2.1.1 _ hq
    by_cases h : 3 ≤ S.length
    · exact .inr ⟨⟨inverse G S,by rw [inverse_card hs]; exact hs.2.2,inverse_row hG S⟩,hpos h⟩
    obtain ⟨u,rfl⟩ := eq_singleton_of_isOddSet hs h
    exact .inl (singleton_star hG (hs.2.1 u (by simp)))
  · intro e
    rw [load_eq]
    simpa only [costs_eq] using hπ.2.1.2 e
  rw [blossom_weight,hπ.2.2]
  simp [prices,GraphicTSP.Matching.total,Function.comp_def]

end Poly.Matching.Graph
