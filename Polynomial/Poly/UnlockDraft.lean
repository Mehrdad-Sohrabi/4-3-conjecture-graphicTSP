import Poly.UnlockOrdinal
import Poly.UnlockReserve

/-! # A polynomial list of rows with an explicit dummy bit -/
namespace Poly.Unlock.Order
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching Turing.MultiTapeTM ComputableInPolyTime
open Poly.Outer Poly.Coupling Poly.Coupling.Machine Poly.Coupling.Source Poly.Coupling.Stack Poly.Coupling.Stack.Bits
open Gap Gap.Separation Gap.Links Gap.Labelled Gap.Terminal Finset

abbrev Row := Bool × List ℕ
abbrev ER := encPair encBool (encList encUnary)
abbrev EL := encList ER

def draft (r : Duo) (l : List Bool) : Row :=
  (l.getD 0 false,(List.range r.1.edges.length).map fun i =>
    if l.getD (i+1) false then 1 else if reserved r i then 2 else 0)

def host (r : Duo) := addEdge r.1 r.2.2 r.2.1
def roll (r : Duo) := (Outer.law (host r)).cells.map fun z => draft r z.value

theorem draft_time : ComputableInPolyTime (fun p : Duo × List Bool => draft p.1 p.2)
    (encPair encDuo Bits.E) ER := by
  unfold draft reserved MGraph.endsN ER Bits.E encDuo
  polytime

theorem host_time : ComputableInPolyTime host encDuo encMGraph := by
  unfold host addEdge encDuo
  polytime

theorem roll_time : ComputableInPolyTime roll encDuo EL := by
  refine mapWithInput (f:=fun r (z : Cell Bits.Vector) => draft r z.value)
    (cells_time (Outer.law_time.comp host_time)) ?_
  exact draft_time.comp ((fst _ _).prod (value_time (snd _ _)))

variable {V E : Type} {L : Ends V E} {J : MGraph} (d : Encoding L.a L.b J) {s t : V}

def base (s t : V) : Duo := (J,d.name s,d.name t)

def extend (s t : V) : Encoding (aug L.a s) (aug L.b t) (addEdge J (d.name s) (d.name t)) where
  name := d.name
  idx := (Equiv.optionCongr d.idx).trans (finSuccEquiv J.edges.length).symm
  nodup := d.nodup
  vertices := d.vertices
  ends := by
    intro e
    cases e with
    | none => rfl
    | some e => exact d.ends e

def label (r : Duo) := Outer.law (host r)
abbrev Index (r : Duo) := Kernel.Idx (label r)
def gen (r : Duo) (j : Index r) : Row := draft r ((label r).cells.get j).value

lemma gen_mem (r : Duo) (j : Index r) : gen r j ∈ roll r :=
  List.mem_map.mpr ⟨_,(label r).cells.get_mem j,rfl⟩

def event (s t : V) (j : Index (base d s t)) (e : Option E) : Bool :=
  (extend d t s).row (label (base d s t)) j e

lemma gen_bit_aux (l : List Bool) : (draft (base d s t) l).1 =
    (host (base d s t)).bits l ((extend d t s).idx none) := rfl

lemma gen_bit (j : Index (base d s t)) : (gen (base d s t) j).1 = event d s t j none :=
  gen_bit_aux d ((label (base d s t)).cells.get j).value

variable [Fintype E]
def mult (row : Row) (e : E) := J.mult row.2 (d.idx e)

variable [Fintype V] [DecidableEq V]

lemma gen_mult_aux (l : List Bool) :
    mult d (draft (base d s t) l) = copies
      (fun e => decide ((exits (A d s t) (A d s t e)).card = 1))
      (fun e => (host (base d s t)).bits l ((extend d t s).idx (some e))) := by
  funext e
  have hl := (d.idx e).isLt
  change List.getD ((List.range J.edges.length).map fun i =>
    if l.getD (i+1) false then 1
    else if reserved (J,d.name s,d.name t) i then 2 else 0) (d.idx e).val 0 = _
  rw [List.getD_eq_getElem _ _ (by simp [hl]),List.getElem_map,List.getElem_range,
    reserve (s:=s) (t:=t) d e]
  rfl

lemma gen_mult (j : Index (base d s t)) :
    mult d (gen (base d s t) j) = copies
      (fun e => decide ((exits (A d s t) (A d s t e)).card = 1))
      (fun e => event d s t j (some e)) :=
  gen_mult_aux d ((label (base d s t)).cells.get j).value

end Poly.Unlock.Order
