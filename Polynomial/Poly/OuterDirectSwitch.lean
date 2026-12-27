import Poly.OuterDirect

/-! # Simultaneous ordinary-cycle switches

Each wire carries a list of wire positions, empty for a direct charge.
Complement the bit precisely when strictly more than half of this list
is absent. For all internal edges of one ordinary circuit use its list
of internal positions. There is no enumeration over subsets of circuits.
-/

namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Poly.Coupling Poly.Coupling.Stack
open Poly.Coupling.Stack.Bits Poly.Block.Matrix Poly.Repair

abbrev Plan := Outer.Input × Table
abbrev encPlan := encPair Outer.encInput encTable

def turn (L : List ℕ) (x : List Bool) (k : ℕ) :=
  if 2 * (L.filter (fun j => !(x.getD j false))).length ≤ L.length then
    x.getD k false
  else !(x.getD k false)

def change (H : MGraph) (T : Table) (x : List Bool) :=
  (indices H).map fun k => turn (T.getD k []) x k

def switched (G : MGraph) (z : Plan) :=
  (joint z.1).cells.map fun i => mask G z.1.1 (change z.1.1 z.2 i.value)

def usePlan (f : Instance → Plan) : Generator := fun p =>
  switched (mgraphOfInput p.1) (f p)

def choices (f : Instance → List Plan) : Generator := fun p =>
  (f p).flatMap (switched (mgraphOfInput p.1))

theorem change_time : ComputableInPolyTime
    (fun z : (MGraph × Table) × List Bool => change z.1.1 z.1.2 z.2)
    (encPair (encPair encMGraph encTable) E) E := by
  unfold change indices turn encTable I E
  polytime

theorem switched_time : ComputableInPolyTime (fun z : MGraph × Plan => switched z.1 z.2)
    (encPair encMGraph encPlan) encMasks := by
  have hp := fst (encPair encMGraph encPlan) (Machine.encCell E)
  have h := Machine.law_parts.comp (joint_time.comp (snd encMGraph encPlan).fst')
  have hc := change_time.comp ((hp.snd'.fst'.fst'.prod hp.snd'.snd').prod
    (Machine.value_time (snd _ _)))
  have hm := mask_time.comp ((hp.fst'.prod hp.snd'.fst'.fst').prod hc)
  exact mapWithInput (f:=fun (z : MGraph × Plan) (i : Cell (List Bool)) =>
    mask z.1 z.2.1.1 (change z.2.1.1 z.2.2 i.value)) h.snd' hm

theorem switched_machine : RunsInPolyTime (encPair encMGraph encPlan) encMasks
    (fun z => switched z.1 z.2) :=
  runsInPolyTime_of_computableInPolyTime switched_time

theorem usePlan_time {f : Instance → Plan} (hf : ComputableInPolyTime f encInstance encPlan) :
    ComputableInPolyTime (usePlan f) encInstance encMasks :=
  switched_time.comp (g:=fun p : Instance => (mgraphOfInput p.1,f p))
    ((mgraphOfInput_polytime.comp (fst _ _)).prod hf)

theorem choices_time {f : Instance → List Plan}
    (hf : ComputableInPolyTime f encInstance (encList encPlan)) :
    ComputableInPolyTime (choices f) encInstance encMasks := by
  have hs := fst encInstance encPlan
  exact flatMapWithInput (f:=fun p : Instance => switched (mgraphOfInput p.1)) hf
    (switched_time.comp (g:=fun q : Instance × Plan => (mgraphOfInput q.1.1,q.2))
    ((mgraphOfInput_polytime.comp hs.fst').prod (snd _ _)))

variable {V F : Type} {a b : F → V} {H : MGraph} {d : Outer.Encoding a b H}
    {D : F → Finset F} {T : Table}

def swap (D : F → Finset F) (C : F → Bool) (e : F) :=
  if 2 * ((D e).filter (fun j => ¬ C j)).card ≤ (D e).card then C e else !(C e)

structure Descent (d : Outer.Encoding a b H) (T : Table) (D : F → Finset F) : Prop where
  distinct : ∀ e, (T.getD (d.idx e).val []).Nodup
  mem : ∀ e j, j ∈ T.getD (d.idx e).val [] ↔ ∃ f ∈ D e, (d.idx f).val = j

theorem Descent.read (h : Descent d T D) (x : List Bool) (e : F) :
    H.bits (change H T x) (d.idx e) = swap D (fun j => H.bits x (d.idx j)) e := by
  let L := T.getD (d.idx e).val []
  let ids := fun f => (d.idx f).val
  have hi : Function.Injective ids := fun _ _ hh => d.idx.injective (Fin.ext hh)
  have hn : L.Nodup := h.distinct e
  have he : L.toFinset = (D e).image ids := by ext j; exact List.mem_toFinset.trans ((h.mem e j).trans mem_image.symm)
  have hs : L.length = (D e).card := by
    rw [← List.toFinset_card_of_nodup hn,he,card_image_of_injective _ hi]
  have ht : (L.filter fun j => !(x.getD j false)).toFinset =
      ((D e).filter fun j => ¬ H.bits x (d.idx j)).image ids := by
    ext j
    simp only [List.mem_toFinset,List.mem_filter,mem_image,mem_filter,Bool.not_eq_true']
    rw [show j ∈ L ↔ _ from h.mem e j]
    simp only [ids,MGraph.bits,Bool.not_eq_true]
    grind
  have hh : H.bits (change H T x) (d.idx e) = turn L x (d.idx e).val := by
    simp [MGraph.bits,change,indices,List.getD_eq_getElem?_getD,(d.idx e).isLt,L]
  rw [hh,turn,hs,← List.toFinset_card_of_nodup (hn.filter _),ht,card_image_of_injective _ hi]
  rfl

end Poly.Outer.Direct
