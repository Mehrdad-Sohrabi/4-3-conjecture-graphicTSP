import Poly.Match

/-! # Taking complements for boundary parity

The two-factor interface preserves row order and all masses, and supplies
the single-edge probability required by boundary coupling.
-/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Batch Poly.Coupling Poly.Primitive Finset
variable {G : MGraph}

def negateMask (m : Mask) := m.map Bool.not

def complementLaw (p : Law Mask) := p.map negateMask

def uniformFactors (G : MGraph) := complementLaw (ordinaryMachine G)
def distinguishedFactors (p : MGraph × Mask) := complementLaw (distinguishedMachine p)

theorem complementLaw_time :
    ComputableInPolyTime complementLaw lawCode lawCode := by
  have h : ComputableInPolyTime negateMask maskCode maskCode := by
    unfold negateMask maskCode
    polytime
  have hp := Machine.law_parts (e:=maskCode)
  exact Machine.law_make.comp (hp.fst'.prod (mapWithInput hp.snd'
    (Machine.make_time (h.comp (Machine.value_time (snd _ _))) (Machine.mass_time (snd _ _)))))

theorem uniformFactors_time :
    ComputableInPolyTime uniformFactors encMGraph lawCode :=
  complementLaw_time.comp ordinaryMachine_time

theorem distinguishedFactors_time :
    ComputableInPolyTime distinguishedFactors leafCode lawCode :=
  complementLaw_time.comp distinguishedMachine_time

theorem complementLaw_eq (p : Law (Finset G.Edge)) :
    complementLaw (p.map (mask G)) = (p.map factor).map (mask G) := by
  have he (M : Finset G.Edge) : negateMask (mask G M) = mask G (factor M) := by
    simp [negateMask,mask,factor,List.map_ofFn,Function.comp_def]
  simp [complementLaw,Law.map,List.map_map,Function.comp_def,he]

def active (G : MGraph) (m : Mask) := Finset.univ.filter
  fun i : G.Edge => m.getD i.val false = true

theorem active_mask (M : Finset G.Edge) : active G (mask G M) = M := by
  ext e
  simp only [active,mem_filter,mem_univ,true_and,Batch.contains,decide_eq_true_eq]

structure FactorSpec (hG : G.WF) (p : Law Mask) : Prop where
  valid : Valid p
  degree : ∀ z ∈ p.cells, ∀ C, (H hG).star C → hits (active G z.value) C = 2
  marginal : ∀ e : G.Edge, p.prob (fun m => m.getD e.val false) true = 2/3
  rows : p.cells.length ≤ G.edges.length + 2
  bits : p.den.size ≤ 3 + G.edges.length.size * (G.edges.length+1)

theorem factor_map {hG : G.WF} {p : Law (Finset G.Edge)}
    (hs : ListSpec (H hG) p) (hc : Cubic (H hG)) :
    FactorSpec hG (complementLaw (p.map (mask G))) := by
  rw [complementLaw_eq]
  refine ⟨(hs.valid.map _).map _,?_,?_,?_,?_⟩
  · intro z hz C hC
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    change hits (active G (mask G y.value)) C = 2
    rw [active_mask]
    exact hs.degree_two hc _ hy _ hC
  · intro e
    have hp := hs.factor_probability e
    rw [Law.prob,Law.score_map]
    simp only [Coupling.indicator,Batch.contains]
    exact hp
  · rw [Law.length_map,Law.length_map]
    simpa using hs.rows
  change p.den.size ≤ _
  simpa using hs.bits

theorem uniformFactors_spec (hG : G.WF) (hd : 1 ≤ G.edges.length)
    (hc : G.IsCubic) (hb : G.NoBridge) : FactorSpec hG (uniformFactors G) := by
  rw [uniformFactors,ordinaryMachine_eq hG hd hc hb]
  exact factor_map (leaf_ordinary hG hd solves hc hb) (cubic_system hG hc hb)

theorem distinguishedFactors_spec (hd : 1 ≤ G.edges.length)
    (hp : Gap.Adaptive.Primitive G) {M : Finset G.Edge}
    (hm : GraphicTSP.Matching.IsPerfectMatching G (· ∈ M)) :
    let p := distinguishedFactors (G,mask G M)
    FactorSpec hp.wf p ∧ ⟨mask G (factor M),p.den/6⟩ ∈ p.cells ∧ 6*(p.den/6) = p.den := by
  obtain ⟨hl,hin,he⟩ := leaf_distinguished hd solves hp hm
  rw [distinguishedFactors,distinguishedMachine_eq hd hp hm]
  refine ⟨factor_map hl (primitive_system hp).1,?_,he⟩
  rw [complementLaw_eq]
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,hin,rfl⟩,rfl⟩

end Poly.Matching.Graph
