import Poly.SlimSolve

/-! # Polynomial search around an LP support

For every fixed radius this search includes all subgraphs obtained by
changing at most that many edge decisions in either the input graph or
the computed support. Only actual tours enter the selection. The
algorithm never tests LP inequalities or the conditions on the core.
-/
namespace Poly.Slim.Near
open GraphicTSP GraphicTSP.Input GraphicTSP.MGraph GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

def flags (H : MGraph) (s : List ℕ) : List Bool :=
  (List.range H.edges.length).map fun i => s.contains i

def listed (H : MGraph) (x : List Bool) : List ℕ :=
  (List.range H.edges.length).filter fun i => x.getD i false

def variants (k : ℕ) (p : MGraph × List ℕ) : List (List Bool) :=
  Enum.hammingBall k (flags p.1 p.2) ++
  Enum.hammingBall k (flags p.1 (List.range p.1.edges.length))

def offer (p : MGraph × List ℕ) : List ℕ :=
  Block.Family.write p.1 p.2 (Suppress.best (p.1.sub p.1.verts p.2))

def menu (k : ℕ) (g : GraphInput) : Menu :=
  chosen g :: (variants k (mgraphOfInput g,Support.indices g)).map
    (fun x => offer (mgraphOfInput g,listed (mgraphOfInput g) x))

theorem flags_time : ComputableInPolyTime (fun p : MGraph × List ℕ => flags p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encBool) := by
  unfold flags
  polytime

theorem variants_time (k : ℕ) : ComputableInPolyTime (variants k)
    (encPair encMGraph (encList encUnary)) (encList (encList encBool)) := by
  have h : ComputableInPolyTime (fun p : MGraph × List ℕ => List.range p.1.edges.length)
      (encPair encMGraph (encList encUnary)) (encList encUnary) := by polytime
  exact (listAppend _).comp ((Enum.hammingBall' k flags_time).prod (Enum.hammingBall' k
    (flags_time.comp ((fst _ _).prod h))))

theorem offer_time : ComputableInPolyTime offer
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  have h : ComputableInPolyTime (fun p : MGraph × List ℕ => p.1.sub p.1.verts p.2)
      (encPair encMGraph (encList encUnary)) encMGraph := by
    unfold MGraph.sub
    simp only [show ∀ (G : MGraph) (i : ℕ), G.edges.getD i (0,0) = G.endsN i from fun _ _ => rfl]
    polytime
  have hw : ComputableInPolyTime
      (fun p : (MGraph × List ℕ) × List ℕ => Block.Family.write p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph (encList encUnary)) (encList encUnary)) (encList encUnary) := by
    unfold Block.Family.write
    polytime
  exact hw.comp (id'.prod (Suppress.best_time.comp h))

theorem menu_time (k : ℕ) : ComputableInPolyTime (menu k) encGraphInput encMenu := by
  have h : ComputableInPolyTime (fun p : MGraph × List Bool => listed p.1 p.2)
      (encPair encMGraph (encList encBool)) (encList encUnary) := by
    unfold listed
    polytime
  have hg := mgraphOfInput_polytime.comp (fst encGraphInput (encList encBool))
  have hl := h.comp (hg.prod (snd _ _))
  exact cons' chosen_time (mapWithInput
    ((variants_time k).comp (mgraphOfInput_polytime.prod Support.indices_time))
    (offer_time.comp (hg.prod hl)))

theorem listed_flags {H : MGraph} {s : List ℕ}
    (hs : s.Sublist (List.range H.edges.length)) : listed H (flags H s) = s := by
  unfold listed
  refine Eq.trans ?_ (Enum.filter_mem_eq_of_sublist hs List.nodup_range)
  refine List.filter_congr fun i hi => ?_
  have hlt := List.mem_range.mp hi
  rw [flags,List.getD_eq_getElem _ _ (by simpa [flags] using hlt),List.getElem_map,List.getElem_range]

def Close (k : ℕ) (H : MGraph) (r s : List ℕ) : Prop :=
  Enum.hamming (flags H r) (flags H s) ≤ k ∨
  Enum.hamming (flags H (List.range H.edges.length)) (flags H s) ≤ k

theorem listed_mem {g : GraphInput} {k : ℕ} {s : List ℕ}
    (hs : s.Sublist (List.range (mgraphOfInput g).edges.length))
    (hd : Close k (mgraphOfInput g) (Support.indices g) s) :
    offer (mgraphOfInput g,s) ∈ menu k g := by
  apply List.mem_cons_of_mem
  refine List.mem_map.mpr ⟨flags (mgraphOfInput g) s,?_,by rw [listed_flags hs]⟩
  rw [variants,List.mem_append,Enum.mem_hammingBall,Enum.mem_hammingBall]
  simpa [Close,flags] using hd

end Poly.Slim.Near
