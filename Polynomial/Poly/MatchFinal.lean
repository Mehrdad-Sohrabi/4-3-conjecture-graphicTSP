import Poly.MatchFrameSpec
import Poly.MatchCompileTime
import Poly.MatchSim

/-! # Section 2 in the multi-tape Turing model

The solver takes just a labelled graph, a binary rational vector and
its total mass. Its output is a law of edge masks, with integer masses
and common denominator in binary. Neither the setup table nor any oracle
or certificate is part of the input.
-/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching Turing.MultiTapeTM ComputableInPolyTime
open Batch Poly.Coupling

abbrev instanceCode := encPair encMGraph valuesCode
abbrev scaledCode := encPair encMGraph (encPair valuesCode encNat)

def withDenominator (p : MGraph × Values × ℕ) :=
  machine ((p.1,Compiler.compile p.1),p.2)

def common (u : Values) : ℕ := ((u.2 :: u.1).map Rat.den).prod

def decomposition (p : MGraph × Values) := withDenominator (p.1,p.2,common p.2)

theorem withDenominator_time : ComputableInPolyTime withDenominator scaledCode lawCode :=
  machine_time.comp (((fst _ _).prod (Compiler.compile_time.comp (fst _ _))).prod (snd _ _))

theorem decomposition_time : ComputableInPolyTime decomposition instanceCode lawCode := by
  have h : ComputableInPolyTime common valuesCode encNat := by
    unfold common valuesCode
    polytime
  exact withDenominator_time.comp ((fst _ _).prod ((snd _ _).prod (h.comp (snd _ _))))

variable {G : MGraph} (hG : G.WF) (hd : 1 ≤ G.edges.length) {x : Point G.Edge} {D : ℕ}

theorem scaled_eq (hs : Scaled D x) (hx : Feasible (H hG) x) (hm : x.mass ≤ 1) :
    withDenominator (G,values x,D) = (decompose (engine hG hd) x D).out.map (mask G) := by
  simp only [withDenominator,Compiler.compile_eq hG hd]
  exact machine_eq hG hd x D hs hx hm

theorem common_eq (x : Point G.Edge) : common (values x) = denom x := by
  simp only [common,values,List.map_cons,List.prod_cons,List.map_ofFn,List.prod_ofFn,
    Function.comp_apply,denom]

theorem decomposition_eq (hx : Feasible (H hG) x) (hm : x.mass ≤ 1) :
    decomposition (G,values x) = (run hG hd x).out.map (mask G) := by
  rw [decomposition,common_eq]
  exact scaled_eq hG hd (denom_ok x) hx hm

def selected (i : ℕ) (m : Mask) := if m.getD i false then 1 else 0

include hd in
theorem decomposition_spec (hx : Feasible (H hG) x) (hm : x.mass = 1) :
    let p := decomposition (G,values x)
    Valid p ∧
    (∀ c ∈ p.cells, c.value.length = G.edges.length ∧ IsPerfectMatching G (G.edgeSet c.value)) ∧
    (∀ e : G.Edge, (Coupling.score (selected e.val) p.cells : ℚ) = p.den * x.r e) ∧
    p.cells.length ≤ G.edges.length+1 ∧
    p.den.size ≤ (denom x).size + G.edges.length.size * (G.edges.length+1) := by
  obtain ⟨hv,hp,he,hl,hb,_,_⟩ := lemma_2_1 hG hd hx hm
  rw [decomposition_eq hG hd hx hm.le]
  refine ⟨hv.map _,?_,?_,by rw [Law.length_map];exact hl,hb⟩
  · intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    have hset : G.edgeSet (mask G y.value) = (· ∈ y.value) := by
      funext e
      exact propext (by rw [MGraph.edgeSet,contains,decide_eq_true_eq])
    exact ⟨List.length_ofFn,hset.symm ▸ hp y hy⟩
  intro e
  rw [Law.score_map]
  have hh : (fun M : Finset G.Edge => selected e.val (mask G M)) = used e := by
    funext M
    simp only [selected,contains,decide_eq_true_eq,used]
  rw [hh]
  exact he _

end Poly.Matching.Graph
