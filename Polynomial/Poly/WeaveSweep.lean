import Poly.WeaveInputs

/-! # Shared-row evaluation on the actual simultaneous outer law

The program sees the same outer row at every member. The address table
retains the selected physical exterior wires. The private tables may be
generated from the entire row, including auxiliary flags or stems.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling Poly.Kernel

abbrev Sheet := ℕ × List ℕ × Dictionary
abbrev ESheet := encPair encUnary (encPair EL EDictionary)
abbrev Payload (β : Type) := (Outer.Input × Sheet) × β
abbrev EPayload {β : Type} (e : β ↪ List Bool) :=
  encPair (encPair Outer.encInput ESheet) e
abbrev Evaluate (β : Type) := β × Common × List Bool → List Offer

def read (u : Sheet) (x : List Bool) : Common :=
  (u.1,u.2.1,pickBorder u.2.2 x)

variable {β : Type} {e : β ↪ List Bool} {a : Payload β} {b : Evaluate β}

def sweepAt (b : Evaluate β) (a : Payload β) (x : List Bool) : Row :=
  let r := read a.1.2 x
  (r,b (a.2,r,x))

def sweep (b : Evaluate β) (a : Payload β) : List Row :=
  (Outer.joint a.1.1).cells.map fun i => sweepAt b a i.value

def allRows (b : Evaluate β) (f : Instance → List (Payload β)) : Make :=
  fun p => (f p).flatMap (sweep b)

abbrev Efficient (e : β ↪ List Bool) (b : Evaluate β) :=
    ComputableInPolyTime b (encPair e (encPair ECommon Program.EB)) (encList EOffer)

theorem sweep_time (hb : Efficient e b) :
    ComputableInPolyTime (sweep b) (EPayload e) (encList ERow) := by
  have law := Machine.law_parts.comp (Outer.joint_time.comp
    (fst (encPair Outer.encInput ESheet) e).fst')
  have a := fst (EPayload e) (Machine.encCell Program.EB)
  have x := Machine.value_time (snd (EPayload e) (Machine.encCell Program.EB))
  have z := a.fst'.snd'
  have r := z.fst'.prod (z.snd'.fst'.prod (pickBorder_time.comp (z.snd'.snd'.prod x)))
  have ans := hb.comp (a.snd'.prod (r.prod x))
  exact mapWithInput (f:=fun p (i : Cell (List Bool)) => sweepAt b p i.value) law.snd' (r.prod ans)

variable {f : Instance → List (Payload β)}

theorem allRows_time (hb : Efficient e b)
    (hf : ComputableInPolyTime f encInstance (encList (EPayload e))) :
    ComputableInPolyTime (allRows b f) encInstance (encList ERow) :=
  flatMapWithInput (f:=fun _ => sweep b) hf ((sweep_time hb).comp (snd _ _))

noncomputable def sample (b : Evaluate β) (a : Payload β) (i : Idx (Outer.joint a.1.1)) :=
  sweepAt b a ((Outer.joint a.1.1).cells.get i).value

theorem appears {t : Trim.Record} (ha : a ∈ f (graphInput G,t)) (i : Idx (Outer.joint a.1.1)) :
    sample b a i ∈ allRows b f (graphInput G,t) :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨_,(Outer.joint a.1.1).cells.get_mem i,rfl⟩⟩

theorem sweep_solve {k : ℕ} (hb : Efficient e b)
    (hf : ComputableInPolyTime f encInstance (encList (EPayload e)))
    (ha : Provides k (allRows b f)) :
    Solves (Residual.solve k (Residual.addRings (outputs (allRows b f)))) :=
  reduction (allRows_time hb hf) ha

end Poly.Weave
