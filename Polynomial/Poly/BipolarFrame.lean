import Poly.BipolarAllowed
import Poly.LayoutStage

/-! # Physical path and turn requests on the computed split graph -/
namespace Poly.Layout
open Gap Gap.Contraction Gap.Links Gap.Separation GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

def search (f : Frame) : Pathway.Input :=
  (((f.2.2.2.2.2.1,1,0),f.2.2.2.1),f.2.2.2.2.1)

def through (p : State × Link) := Pathway.extend (search (stage p.1)) [p.2]
def prescribed (p : State × ℕ × Pathway.Turns) :=
  Pathway.turn (search (stage p.1),p.2)

theorem search_time : ComputableInPolyTime search EF Pathway.EPath := by
  have hf : ComputableInPolyTime (@id Frame) EF EF := id'
  have h := hf.snd'.snd'.snd'
  exact (((h.snd'.snd'.fst'.prod ((const 1).prod (const 0))).prod h.fst').prod h.snd'.fst')

theorem through_time : ComputableInPolyTime through (encPair ES Pathway.EK) ET := by
  have h := search_time.comp stage_time
  have hh : ComputableInPolyTime (fun p : State × Link => [p.2])
      (encPair ES Pathway.EK) ET := by fun_prop
  exact Pathway.extend_time.comp (g:=fun p : State × Link => (search (stage p.1), [p.2])) ((h.comp (fst ES Pathway.EK)).prod hh)

theorem prescribed_time : ComputableInPolyTime prescribed
    (encPair ES (encPair encUnary Pathway.ETurns)) ET :=
  Pathway.turn_time.comp (g:=fun p : State × ℕ × Pathway.Turns => (search (stage p.1),p.2)) (((search_time.comp stage_time).comp (fst _ _)).prod (snd _ _))

theorem prescribed_machine : RunsInPolyTime
    (encPair ES (encPair encUnary Pathway.ETurns)) ET prescribed :=
  runsInPolyTime_of_computableInPolyTime prescribed_time

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Trim.Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame}

theorem code_ne (a : Edge C.packing G) : code a ≠ (0,0) := by
  have h : a.val.1 ≠ a.val.2 := a.property.1.ne
  intro hh
  unfold code sorted at hh
  split_ifs at hh <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh <;>
    apply h <;> apply Fin.ext <;> omega

theorem edgeCode_inj (d : Trim.Record) (C : Cover G) (s t : List ℕ) :
    Function.Injective (edgeCode d C s t) := by
  rintro (_|a) (_|b) he
  · rfl
  · exact (code_ne b.val (congrArg Prod.fst he.symm)).elim
  · exact (code_ne a.val (congrArg Prod.fst he)).elim
  exact congrArg some (Subtype.ext (code_inj (congrArg Prod.fst he)))

theorem Framed.model (h : Trim.Recorded d C) (hf : Framed d C o x s f) :
    Pathway.Model (point d C f.2.1) (edgeCode d C f.1 f.2.1)
      (split d C f.1 f.2.1) none (search f) := by
  refine ⟨⟨hf.rows,rfl,rfl,by simp [split,Ear.Layer.pair,Separation.split],
    hf.linked.noCut,hf.linked.connected⟩,edgeCode_inj _ _ _ _,?_,endpoints h⟩
  intro z
  change z ∈ f.2.2.2.2.1 ↔ _
  rw [hf.active]
  exact network_mem h

theorem Framed.path (h : Trim.Recorded d C) (hf : Framed d C o x s f)
    (a : Edges d C f.1 f.2.1) :
    let J := edgeCode d C f.1 f.2.1
    let R := Pathway.setOfLinks J (Pathway.extend (search f) [J (some a)])
    none ∉ R ∧ some a ∈ R ∧ Path (split d C f.1 f.2.1) R (some none) none :=
  (hf.model h).single (hf.linked.loopless (some a)) (Option.some_ne_none _)

theorem Framed.turn (h : Trim.Recorded d C) (hf : Framed d C o x s f)
    {q : Points d C f.2.1} (hq : q ≠ some none) (hq' : q ≠ none)
    {permit : Option (Edges d C f.1 f.2.1) → Option (Edges d C f.1 f.2.1) → Prop}
    (hc : Allowed (split d C f.1 f.2.1) q permit)
    {r : Pathway.Turns}
    (hr : Pathway.Catalog (split d C f.1 f.2.1) (edgeCode d C f.1 f.2.1) q permit r) :
    let L := split d C f.1 f.2.1
    let J := edgeCode d C f.1 f.2.1
    let A := Pathway.setOfLinks J (Pathway.turn (search f,point d C f.2.1 q,r))
    none ∉ A ∧ Path L A (some none) none ∧
      ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (L.a i = q ∨ L.b i = q) ∧
        (L.a j = q ∨ L.b j = q) ∧ permit i j :=
  (hf.model h).allowed hf.linked hq hq' hc hr

end Poly.Layout
