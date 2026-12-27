import Poly.UnlockQuiet
import Poly.UnlockAssembly
import Poly.WeaveRate

/-! # Registering the strict table at a station with ambient vertex numbers -/
namespace Poly.Unlock.Register
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Block Poly.Weave Poly.Unlock.Seam
open Gap Gap.Labelled Finset
open scoped Classical

def encodeRow (H : MGraph) (B : Rows) := H.edges.map fun e =>
  matrixEntry B (H.verts.idxOf e.1) (H.verts.idxOf e.2)

def question (p : Rows × Station) : Route :=
  let u := p.2
  (induced p.1 u.1.1.verts,pos u.1.1.verts (u.1.2.1,u.1.2.2.1))

def register (u : Station) (B : Trim.Pair) : Station :=
  (u.1,u.2.1,encodeRow u.1.1 B.1 :: encodeRow u.1.1 B.2 :: u.2.2)

def enrichBy (f : Route → Trim.Pair) (p : Rows × Station) := register p.2 (f (question p))
abbrev enrich := enrichBy whole

theorem encode_time : ComputableInPolyTime (fun p : MGraph × Rows => encodeRow p.1 p.2)
    (encPair encMGraph ER) EL := by
  unfold encodeRow matrixEntry ER EL;polytime

theorem question_time : ComputableInPolyTime question (encPair ER Weave.ES) ERoute := by
  have hx := (snd ER Weave.ES).fst'
  have hv := GraphicTSP.Matching.verts' hx.fst'
  exact (induced_time.comp ((fst _ _).prod hv)).prod
    (pos_time.comp (hv.prod (hx.snd'.fst'.prod hx.snd'.snd'.fst')))

theorem register_time : ComputableInPolyTime (fun p : Station × Trim.Pair => register p.1 p.2)
    (encPair Weave.ES EP) Weave.ES := by
  have hx := fst Weave.ES EP
  have hb := snd Weave.ES EP
  have hg := hx.fst'.fst'
  exact hx.fst'.prod (hx.snd'.fst'.prod (cons' (encode_time.comp (hg.prod hb.fst'))
    (cons' (encode_time.comp (hg.prod hb.snd')) hx.snd'.snd')))

theorem enrich_by_time {f : Route → Trim.Pair} (hf : ComputableInPolyTime f ERoute EP) :
    ComputableInPolyTime (enrichBy f) (encPair ER Weave.ES) Weave.ES :=
  register_time.comp ((snd _ _).prod (hf.comp question_time))

variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)} {H : MGraph}
    (z : Inside G S H)

include z in
lemma locate_station : Located (Equiv.refl (Fin n)) S H.verts :=
  ⟨z.wf.1,z.bound,fun v => (mem_elems (n:=n) (i:=v)).symm.trans (by rw [z.sites])⟩

noncomputable def numbering := (locate_station z).chart

theorem edge_read (B : Rows) (e : H.Edge) :
    H.mult (encodeRow H B) e =
      back (numbering z) B ⟨z.a e,z.mem_a e⟩ ⟨z.b e,z.mem_b e⟩ := by
  have hx := (locate_station z).index ⟨z.a e,z.mem_a e⟩
  have hy := (locate_station z).index ⟨z.b e,z.mem_b e⟩
  rw [back,numbering,tourMatrix,← hx,← hy,MGraph.mult,encodeRow,List.getD_eq_getElem _ _ (by simp [e.isLt]),
    List.getElem_map]
  rfl

def Joins (x y : Fin n) (e : H.Edge) :=
  (x = z.a e ∧ y = z.b e) ∨ (y = z.a e ∧ x = z.b e)

def Full (M : SimpleGraph (Fin n)) :=
  ∀ x y : ↥S, M.Adj x.val y.val → ∃! e, Joins z x.val y.val e

variable {B : Rows}

lemma restored (hf : Full z M) (hs : ∀ x y, back (numbering z) B x y = back (numbering z) B y x)
    (hh : ∀ x y, ¬ (Blocks.part M S).Adj x y → back (numbering z) B x y = 0)
    (x y : ↥S) :
    tourMatrix n (put n H (encodeRow H B)) x.val y.val = back (numbering z) B x y := by
  let W := H.mult (encodeRow H B)
  have has (e : H.Edge) (he : Joins z x.val y.val e) : W e = back (numbering z) B x y := by
    rw [show W e = _ from edge_read z B e]
    rcases he with ⟨hx,hy⟩|⟨hy,hx⟩
    · exact congrArg₂ _ (Subtype.ext hx.symm) (Subtype.ext hy.symm)
    rw [hs x y];exact congrArg₂ _ (Subtype.ext hy.symm) (Subtype.ext hx.symm)
  have hm (e : H.Edge) (he : ¬Joins z x.val y.val e) :
      ((if y.val = z.b e then if x.val = z.a e then W e else 0 else 0) +
        (if y.val = z.a e then if x.val = z.b e then W e else 0 else 0)) = 0 := by
    unfold Joins at he
    split_ifs <;> grind
  rw [z.written,Gap.Labelled.matrix]
  by_cases ha : M.Adj x.val y.val
  · obtain ⟨e,he,hu⟩ := hf x y ha
    rw [sum_eq_single e]
    · rw [← has e he]
      have hne := (z.physical e).ne
      unfold W Joins at *
      split_ifs <;> grind
    · exact fun e' _ hn => hm e' (fun hh => hn (hu e' hh))
    simp
  rw [hh _ _ ha]
  apply sum_eq_zero
  intro e _
  by_cases he : Joins z x.val y.val e
  · have hw := (has e he).trans (hh _ _ ha)
    unfold W at hw
    simp [hw]
  exact hm _ he

end Poly.Unlock.Register
