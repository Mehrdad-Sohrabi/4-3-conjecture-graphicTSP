import Poly.Kernel

namespace Poly.Kernel
open GraphicTSP GraphicTSP.Matching Finset
open Gap.Adaptive Gap.Adaptive.Peripheral Poly.Matching.Batch Poly.Matching.Graph Poly.Coupling
variable {G : MGraph}

def StrongRow (G : MGraph) (b : G.Edge) (S T : Finset ℕ) (p : Law Mask) : Prop :=
  ∃ y ∈ p.cells, 6*y.mass = p.den ∧ MixedBoundary S b (G.edgeSet y.value) ∧
    MixedBoundary T b (G.edgeSet y.value)

/-- Both alternatives in Section 3 with all single-edge marginals. -/
theorem distribution_spec (h : Primitive G) (hs : SimpleStars G)
    (hc : ThreeConnected G) (hn : G.NoBridge) (b : G.Edge) :
    let x := (G,b.val)
    let S := (first x).toFinset
    let T := (second x).toFinset
    let p := distribution x
    LeafSpec G p ∧ RimAt G (G.ends b).1 S ∧ (G.ends b).2 ∉ S ∧
      ((single x = true ∧ ¬∃ U, Disjoint S U ∧ (G.ends b).2 ∈ U ∧ InducedRim G U) ∨
        (single x = false ∧ Disjoint S T ∧ RimAt G (G.ends b).2 T ∧ StrongRow G b S T p)) := by
  let x := (G,b.val)
  let z := (G.ends b).1
  let c := (G.ends b).2
  let S := (first x).toFinset
  let T := (second x).toFinset
  have hb : Joins b z c := Or.inl rfl
  have hf : first x = Rim.solve ((G,z),[c]) := by
    simp only [first,x,MGraph.endsN_eq b.isLt,z,c]
  have ha : second x = Rim.solve ((G,c),first x) := by
    change Rim.solve ((G,(G.endsN b.val).2),first x) = _
    rw [MGraph.endsN_eq b.isLt]
  have htest : single x = (Rim.choices G c (first x)).isEmpty := by
    change (Rim.choices G (G.endsN b.val).2 (first x)).isEmpty = _
    rw [MGraph.endsN_eq b.isLt]
  have hd : 1 ≤ G.edges.length := Nat.le_trans (Nat.succ_pos _) b.isLt
  have hfirst : RimAt G z S ∧ c ∉ S := by
    unfold S
    rw [hf]
    exact Rim.first h hs hc hb
  have hx := Rim.disjoint_test h hs c (first x)
  by_cases hq : Rim.choices G c (first x) = []
  · have he : single x = true := by simp [htest,hq]
    have ha₀ : distribution x = ordinaryMachine G := by rw [distribution,ite_eq_left he]
    refine ⟨?_,hfirst.1,hfirst.2,Or.inl ⟨he,fun hu => (hx.mpr hu) hq⟩⟩
    change LeafSpec G (distribution x)
    rw [ha₀]
    exact ordinaryMachine_spec h.wf hd h.cubic hn
  have he : single x = false := by simp [htest,hq]
  obtain ⟨U,hdu,hcu,hu⟩ := hx.mp hq
  have hh : Disjoint S T ∧ RimAt G c T := by
    unfold T
    rw [ha]
    exact Rim.second h hs hc hb hfirst.1 hdu hcu hu
  have hsp : IsPerfectMatching G (G.edgeSet (special x)) ∧
      MixedBoundary S b (G.edgeSet (special x)) ∧ MixedBoundary T b (G.edgeSet (special x)) := by
    have heq : G.edgeSet (special x) = G.edgeSet (picked x) := align_eq _
    rw [heq]
    exact Spare.correct h hs hfirst.1.induced hh.2.induced hh.1 hb hfirst.1.contains hh.2.contains
  have hlen : (special x).length = G.edges.length := by simp [special,align,x]
  have heq : distribution x = distinguishedMachine (G,special x) := by
    rw [distribution,ite_eq_right (by rw [he]; decide)]
  obtain ⟨hl,hmem,hden⟩ := raw_distinguished hd h hlen hsp.1
  rw [← heq] at hl hmem hden
  exact ⟨hl,hfirst.1,hfirst.2,Or.inr ⟨he,hh.1,hh.2,_,hmem,hden,hsp.2⟩⟩

end Poly.Kernel
