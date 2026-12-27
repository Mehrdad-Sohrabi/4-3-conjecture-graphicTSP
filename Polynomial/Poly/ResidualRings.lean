import Poly.ResidualScripts
import Poly.PackingMasks

/-! # Remove the good packing case from both remaining interfaces

The computed list is augmented with the canonical parity of the retained
rings. Its doubled tree is rebuilt and compared against all other rows.
-/
namespace Poly.Residual
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Outer.Direct

def addRings (f : Generator) : Generator := fun p => PackingMasks.generator p ++ f p

theorem addRings_time {f : Generator} (hf : ComputableInPolyTime f encInstance encMasks) :
    ComputableInPolyTime (addRings f) encInstance encMasks :=
  listAppend' PackingMasks.generator_time hf

def Hard (k : ℕ) {n : ℕ} {G : SimpleGraph (Fin n)} (C : Gap.Cover G) (d : Trim.Record) :=
  Gap.TwoConnected G ∧ 4 ≤ n ∧ ¬ Covered k G ∧ Trim.Recorded d C ∧ ¬ PackingMasks.Good C d

def Needs (k : ℕ) (f : Generator) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {C : Gap.Cover G} {d : Trim.Record},
    Hard k C d → Bounds C (f (graphInput G,d))

theorem needs_suffice {k : ℕ} {f : Generator} (h : Needs k f) : Remaining k (addRings f) := by
  intro n G hg hn hu C d hd
  by_cases hp : PackingMasks.Good C d
  · exact more (PackingMasks.bounds hg hn hd hp) fun _ hy => List.mem_append.mpr (.inl hy)
  exact more (h ⟨hg,hn,hu,hd,hp⟩) fun _ hy => List.mem_append.mpr (.inr hy)

theorem masks {k : ℕ} {f : Generator}
    (hf : ComputableInPolyTime f encInstance encMasks) (h : Needs k f) :
    Solves (tour (Matrix.select (both k (addRings f)))) :=
  reduction (addRings_time hf) (needs_suffice h)

def NeedsScripts (k : ℕ) (f : Instance → List Script) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {C : Gap.Cover G} {d : Trim.Record},
    Hard k C d → ∃ s ∈ f (graphInput G,d), Installed C d s

theorem masked_scripts {k : ℕ} {f : Instance → List Script}
    (hf : ComputableInPolyTime f encInstance (encList encScript)) (h : NeedsScripts k f) :
    Solves (tour (Matrix.select (both k (addRings (Outer.Direct.choices (plans f)))))) := by
  refine masks (choices_time (plans_time hf)) ?_
  intro n G C d hH
  obtain ⟨s,hs,hh⟩ := h hH
  simp only [Outer.Direct.choices,mgraphOfInput_graphInput]
  exact more (hh.bounds hH.2.2.2.1) fun _ hy =>
    List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,hy⟩

end Poly.Residual
