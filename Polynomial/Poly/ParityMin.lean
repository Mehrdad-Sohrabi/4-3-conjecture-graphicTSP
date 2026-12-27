import Poly.ParityWrite

/-! # The best connected completion of any of the offered parity masks
Only the masks have to be generated. Even an invalid mask is harmless.
The doubled spanning tree is an unconditional fallback. -/
namespace Poly.Repair
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Poly.Block Poly.Block.Matrix

abbrev Masks := List (List Bool)
abbrev encMasks := encList (encList encBool)
abbrev Generator := Instance → Masks

def candidates (H : MGraph) (ys : Masks) := ys.map (tourOfCover H)
def decideBest (H : MGraph) (ys : Masks) := pick H (candidates H ys)
def solver (f : Generator) : Enumerate := fun p =>
  let H := mgraphOfInput p.1
  [mat H (decideBest H (f p))]

variable {f : Generator} {n : ℕ} {G : SimpleGraph (Fin n)}

theorem best_time : ComputableInPolyTime (fun p : MGraph × Masks => decideBest p.1 p.2)
    (encPair encMGraph encMasks) (encList encUnary) :=
  by
    have h : ComputableInPolyTime (fun q : (MGraph × Masks) × List Bool => q.1.1.tourOfCover q.2)
        (encPair (encPair encMGraph encMasks) (encList encBool)) (encList encUnary) :=
      tourOfCover_polytime.comp ((fst _ _).fst'.prod (snd _ _))
    have h' : ComputableInPolyTime (fun p : MGraph × Masks => candidates p.1 p.2)
        (encPair encMGraph encMasks) encMenu :=
      mapWithInput (f:=fun p : MGraph × Masks => tourOfCover p.1) (snd _ _) h
    exact pick_time.comp (g:=fun p : MGraph × Masks => (p.1,candidates p.1 p.2))
      ((fst encMGraph encMasks).prod h')

theorem solver_time (hf : ComputableInPolyTime f encInstance encMasks) :
    ComputableInPolyTime (solver f) encInstance encTables := by
  have hg := mgraphOfInput_polytime.comp (fst encGraphInput Trim.ERecord)
  have hm := mat_time.comp (hg.prod (best_time.comp (hg.prod hf)))
  exact cons' hm (const [])

def Supports (G : SimpleGraph (Fin n)) (ys : Masks) (t : Fin n → Fin n → ℕ) :=
  ∃ F ∈ ys, (ofSimpleGraph G).bits F = (ofSimpleGraph G).oddPart ((labels G).mult t)

theorem dominates (hn : 2 ≤ n) (hc : G.Connected) (ys : Masks) :
    let H := ofSimpleGraph G
    let b := decideBest H ys
    let t := tourMatrix n (mat H b)
    Gap.Tour G t ∧ ∀ s, Gap.Tour G s → Supports G ys s → Gap.length t ≤ Gap.length s := by
  let H := ofSimpleGraph G
  let b := decideBest H ys
  have hw := wf_ofSimpleGraph G
  have hcon := (isSimpleConn_ofSimpleGraph hn hc).2.1
  have hk := pick_spec hw hcon (candidates H ys)
  dsimp only
  rw [mat_eq]
  refine ⟨unpack_tour hk.1,?_⟩
  intro s ht hs
  obtain ⟨F,hF,eq⟩ := hs
  have he := (translates G ht).1
  rw [encodeMatrix,mult_ofFn] at he
  have hcard : 1 ≤ H.card := by rw [show H.card = n from card_ofSimpleGraph G]; omega
  obtain ⟨htour,hle⟩ := repair hw hcon hcard he eq
  have hp : b.sum ≤ (H.tourOfCover F).sum :=
    hk.2 _ (List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_,hF,rfl⟩,(isTourB_iff hw _).mpr htour⟩))
  rw [unpack_cost,← (labels G).size ht]
  exact Nat.cast_le.mpr ((size_mult_le b).trans (hp.trans hle))

end Poly.Repair
