import Poly.MatchFinal
import Poly.MatchLeaves

/-! # Deterministic machines at cubic leaves

Each machine starts with just the labelled graph, and optionally the
edge mask of the distinguished perfect matching. The latter entry is
prepended at mass 1/6 and is retained even if the same matching occurs
again in the residual decomposition.
-/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching Turing.MultiTapeTM ComputableInPolyTime
open Batch Poly.Coupling Poly.Primitive

abbrev leafCode := encPair encMGraph maskCode

def uniformValues (G : MGraph) : Values :=
  ((List.range G.edges.length).map (fun _ => 1/3),1)

def residualValues (p : MGraph × Mask) : Values :=
  ((List.range p.1.edges.length).map (fun i =>
    (2 - (if p.2.getD i false then 1 else 0))/6),5/6)

def ordinaryMachine (G : MGraph) := withDenominator (G,uniformValues G,3)

def putSixth (p : Mask × Law Mask) : Law Mask :=
  ⟨p.2.den,⟨p.1,p.2.den/6⟩ :: p.2.cells⟩

def distinguishedMachine (p : MGraph × Mask) :=
  putSixth (p.2,withDenominator (p.1,residualValues p,6))

theorem ordinaryMachine_time :
    ComputableInPolyTime ordinaryMachine encMGraph lawCode := by
  have hu : ComputableInPolyTime uniformValues encMGraph valuesCode := by
    unfold uniformValues valuesCode
    apply ComputableInPolyTime.prod _ (const 1)
    have hs : ComputableInPolyTime (fun G : MGraph => List.range G.edges.length)
        encMGraph (encList encUnary) := by polytime
    exact mapWithInput hs (const _)
  exact withDenominator_time.comp (id'.prod (hu.prod (const 3)))

theorem residualValues_time :
    ComputableInPolyTime residualValues leafCode valuesCode := by
  unfold residualValues
  apply ComputableInPolyTime.prod _ (const _)
  apply mapWithInput
  · unfold leafCode
    polytime
  apply rat_div' _ (const 6)
  apply rat_sub' (const 2)
  exact ComputableInPolyTime.ite (listGetDWithInput (fst _ _).snd' (snd _ _) false)
    (const 1) (const 0)

theorem putSixth_time :
    ComputableInPolyTime putSixth (encPair maskCode lawCode) lawCode := by
  have h := Machine.law_parts.comp (snd maskCode lawCode)
  exact Machine.law_make.comp (h.fst'.prod
    (cons' (Machine.make_time (fst _ _) (binary_div' h.fst' (const 6))) h.snd'))

theorem distinguishedMachine_time :
    ComputableInPolyTime distinguishedMachine leafCode lawCode :=
  putSixth_time.comp ((snd _ _).prod (withDenominator_time.comp
    ((fst _ _).prod (residualValues_time.prod (const 6)))))

variable {G : MGraph} (hG : G.WF) (hd : 1 ≤ G.edges.length)

theorem ordinaryMachine_eq (hc : G.IsCubic) (hb : G.NoBridge) :
    ordinaryMachine G = (ordinary (engine hG hd)).map (mask G) := by
  have h : uniformValues G = values (thirds G.Edge) := by
    unfold uniformValues
    rw [tabulate]
    rfl
  rw [ordinaryMachine,h]
  exact scaled_eq hG hd (thirds_scaled _) (cubic_point (cubic_system hG hc hb)) le_rfl

theorem residualValues_eq (M : Finset G.Edge) :
    residualValues (G,mask G M) = values (remainder M) := by
  unfold residualValues
  rw [tabulate]
  refine Prod.ext ?_ rfl
  apply congrArg List.ofFn
  funext i
  simp only [contains,decide_eq_true_eq]
  rfl

theorem distinguishedMachine_eq (hp : Gap.Adaptive.Primitive G)
    {M : Finset G.Edge} (hm : IsPerfectMatching G (· ∈ M)) :
    distinguishedMachine (G,mask G M) = (distinguished (engine hp.wf hd) M).map (mask G) := by
  obtain ⟨hc,hn⟩ := primitive_system hp
  have hx := valid_residual hc hn ((perfect_iff hp.wf _).mpr hm)
  rw [distinguishedMachine,residualValues_eq,scaled_eq hp.wf hd (remainder_scaled M)
    hx (by norm_num [remainder])]
  rfl

end Poly.Matching.Graph
