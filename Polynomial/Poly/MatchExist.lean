import Poly.MatchTutte

/-! # Lifting a simple perfect matching in the presence of parallel labels -/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching Finset
variable {G : MGraph} (hG : G.WF)

include hG

theorem lifts {N : (Cuts.simple (left hG) (right hG)).Subgraph} (hN : N.IsPerfectMatching) :
    ∃ M, IsPerfectMatching G M := by
  let arm (e : G.Edge) (u : Vertex G) := left hG e = u ∨ right hG e = u
  let P (e : G.Edge) := ∃ u v, N.Adj u v ∧ arm e u ∧ arm e v ∧
    ∀ f, arm f u → arm f v → e ≤ f
  classical
  let M := univ.filter P
  have orient {e u} (he : P e) (hu : arm e u) :
      ∃ v, N.Adj u v ∧ arm e v ∧ ∀ f, arm f u → arm f v → e ≤ f := by
    obtain ⟨i,j,hij,hi,hj,hmin⟩ := he
    have hne := (N.adj_sub hij).ne
    have hmem : i = u ∨ j = u := by unfold arm at *; grind
    rcases hmem with rfl|rfl
    · exact ⟨j,hij,hj,hmin⟩
    exact ⟨i,hij.symm,hi,fun f h₁ h₂ => hmin f h₂ h₁⟩
  refine ⟨(· ∈ M),?_⟩
  intro i hi
  let u : Vertex G := ⟨i,List.mem_toFinset.mpr hi⟩
  obtain ⟨v,hv,huniq⟩ := hN.1 (hN.2 u)
  obtain ⟨_,g,hg,hg'⟩ := N.adj_sub hv
  let A := univ.filter fun e => arm e u ∧ arm e v
  have hn : A.Nonempty := ⟨g,mem_filter.mpr ⟨mem_univ _,hg,hg'⟩⟩
  let e := A.min' hn
  have he : e ∈ A := min'_mem _ _
  obtain ⟨he₁,he₂⟩ := (mem_filter.mp he).2
  have hle (f : G.Edge) (hu : arm f u) (hw : arm f v) : e ≤ f :=
    min'_le _ _ (mem_filter.mpr ⟨mem_univ _,hu,hw⟩)
  have hP : P e := ⟨u,v,hv,he₁,he₂,hle⟩
  change degIn G (· ∈ M) u.val = 1
  rw [← star_degree hG M u]
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext f
  simp only [M,mem_inter,mem_filter,mem_univ,true_and,mem_singleton]
  refine ⟨?_,fun h => h.symm ▸ ⟨he₁,hP⟩⟩
  rintro ⟨hf,hf'⟩
  obtain ⟨w,hw,hw',hle'⟩ := orient hf' hf
  obtain rfl := huniq _ hw
  exact le_antisymm (hle' _ he₁ he₂) (hle _ hf hw')

theorem exists_matching {x : Point G.Edge} (hx : Feasible (H hG) x) (hp : 0 < x.mass) :
    ∃ M, IsPerfectMatching G M := by
  obtain ⟨M,hM⟩ := Cuts.exists_simple (left hG) (right hG) hx hp
  exact lifts hG hM

end Poly.Matching.Graph
