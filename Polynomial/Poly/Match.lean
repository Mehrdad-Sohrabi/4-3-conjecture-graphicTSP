import Poly.MatchLeafMachines

/-! # Encoded matching-law certificates at the leaves -/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching Turing.MultiTapeTM Batch Poly.Coupling Poly.Primitive

variable {G : MGraph}

/-- The properties needed at a cubic leaf, stated directly on the bit masks. -/
structure LeafSpec (G : MGraph) (p : Law Mask) : Prop where
  valid : Valid p
  perfect : ∀ y ∈ p.cells, y.value.length = G.edges.length ∧
    IsPerfectMatching G (G.edgeSet y.value)
  third : ∀ e : G.Edge, 3 * Coupling.score (selected e.val) p.cells = p.den
  rows : p.cells.length ≤ G.edges.length + 2
  bits : p.den.size ≤ 3 + G.edges.length.size * (G.edges.length+1)

theorem leaf_map {hG : G.WF} {p : Law (Finset G.Edge)}
    (hs : ListSpec (H hG) p) : LeafSpec G (p.map (mask G)) := by
  refine ⟨hs.valid.map _,?_,?_,?_,?_⟩
  · intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    have hset : G.edgeSet (mask G y.value) = (· ∈ y.value) := by
      funext e
      exact propext (by rw [MGraph.edgeSet,contains,decide_eq_true_eq])
    exact ⟨List.length_ofFn,hset.symm ▸ (perfect_iff hG _).mp (hs.perfect y hy)⟩
  · intro e
    rw [Law.score_map]
    have hh : (fun M : Finset G.Edge => selected e.val (mask G M)) = used e := by
      funext M
      simp only [selected,contains,decide_eq_true_eq,used]
    rw [hh]
    exact hs.third _
  · rw [Law.length_map]
    simpa using hs.rows
  change p.den.size ≤ _
  simpa using hs.bits

theorem ordinaryMachine_spec (hG : G.WF) (hd : 1 ≤ G.edges.length)
    (hc : G.IsCubic) (hb : G.NoBridge) : LeafSpec G (ordinaryMachine G) := by
  rw [ordinaryMachine_eq hG hd hc hb]
  exact leaf_map (leaf_ordinary hG hd solves hc hb)

theorem distinguishedMachine_spec (hd : 1 ≤ G.edges.length)
    (hp : Gap.Adaptive.Primitive G) {M : Finset G.Edge}
    (hm : IsPerfectMatching G (· ∈ M)) :
    let p := distinguishedMachine (G,mask G M)
    LeafSpec G p ∧ ⟨mask G M,p.den/6⟩ ∈ p.cells ∧ 6*(p.den/6) = p.den := by
  obtain ⟨hl,hin,he⟩ := leaf_distinguished hd solves hp hm
  rw [distinguishedMachine_eq hd hp hm]
  exact ⟨leaf_map hl,List.mem_map.mpr ⟨_,hin,rfl⟩,he⟩

theorem mask_set (m : Mask) (h : m.length = G.edges.length) :
    mask G (Finset.univ.filter (fun i : G.Edge => m.getD i.val false = true)) = m := by
  apply List.ext_getElem
  · simp [mask,h]
  intro i hi hi'
  simp only [mask,List.getElem_ofFn,Finset.mem_filter,Finset.mem_univ,true_and]
  change decide (m.getD i false = true) = m[i]
  rw [List.getD_eq_getElem _ _ hi']
  simp

theorem raw_distinguished (hd : 1 ≤ G.edges.length) (hp : Gap.Adaptive.Primitive G)
    {m : Mask} (h : m.length = G.edges.length) (hm : IsPerfectMatching G (G.edgeSet m)) :
    let p := distinguishedMachine (G,m)
    LeafSpec G p ∧ ⟨m,p.den/6⟩ ∈ p.cells ∧ 6*(p.den/6) = p.den := by
  let M := Finset.univ.filter (fun i : G.Edge => m.getD i.val false = true)
  have hM : IsPerfectMatching G (· ∈ M) := by
    have he : (fun i => i ∈ M) = G.edgeSet m := by ext; simp [M,MGraph.edgeSet]
    rw [he]
    exact hm
  have hx := distinguishedMachine_spec hd hp hM
  rw [show mask G M = m from mask_set m h] at hx
  exact hx

end Poly.Matching.Graph
