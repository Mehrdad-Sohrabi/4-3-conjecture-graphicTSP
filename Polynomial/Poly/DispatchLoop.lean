import Poly.DispatchIsolation

/-! # The loop over the remaining components

An answer lists the members to retire, exterior labels to install, a
local height function, and an optional off-core edge. The edge (0,0)
denotes no change. The iteration stores no graphs or witness trees.
It retains a set of unreached names, sparse overrides, and a history
of pairs (unreached set, contact used). Replaying one step on each
history entry recovers the chosen labels and ranks. -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Job := Input × ℕ
abbrev Answer := List ℕ × List Pair × List ℕ × Pair
abbrev Method := InputS → Answer
abbrev Tick := List ℕ × Bank × Bank
abbrev EJob := encPair EI encUnary
abbrev EAns := encPair EL (encPair EE (encPair EL EP))
abbrev ETick := encPair EL (encPair EBank EBank)

def task (j : Job) (s : List ℕ) : State := (j.1,j.2,s.headD j.2,s)
def stamp (j : Job) (a : Tick) : Patch := (a.1,ask j.1.2 a.2.1 (parcel (task j a.1)))
def play (f : Method) (j : Job) (k : Patch) : Answer := f (k.2,task j k.1)
def register (p : State) (z : Pair) (b : Bank) :=
  if z != (0,0) && z.1 < order p.1.2 && z.2 < order p.1.2 then
    (hangingSet p.1 (parcel p) (center p) z,z) :: b else b

def advance (f : Method) (j : Job) (a : Tick) (_ : ℕ) : Tick :=
  if a.1.isEmpty then a else
  let k := stamp j a
  let ans := play f j k
  (off a.1 ans.1,register (task j a.1) ans.2.2.2 a.2.1,k::a.2.2)

def init (j : Job) : Tick := (avoid (pieces j.1.2) j.2,[],[])
def drive (f : Method) (j : Job) (a : Tick) (l : List ℕ) := l.foldl (advance f j) a
def replay (f : Method) (j : Job) :=
  (drive f j (init j) (pieces j.1.2)).2.2.reverse

variable {α : Type} {e : α ↪ List Bool} {j : α → Job} {s : α → List ℕ}
    {k : α → Patch} {a : α → Tick} {f : Method}

theorem task_time (hj : ComputableInPolyTime j e EJob) (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun u => task (j u) (s u)) e ES :=
  hj.fst'.prod (hj.snd'.prod ((listHeadDWithInput hs hj.snd').prod hs))

theorem stamp_time (hj : ComputableInPolyTime j e EJob) (ha : ComputableInPolyTime a e ETick) :
    ComputableInPolyTime (fun u => stamp (j u) (a u)) e EChange :=
  ha.fst'.prod (ask_time hj.fst'.snd' ha.snd'.fst' (parcel_time.comp (task_time hj ha.fst')))

theorem play_time (hf : ComputableInPolyTime f EIS EAns)
    (hj : ComputableInPolyTime j e EJob) (hk : ComputableInPolyTime k e EChange) :
    ComputableInPolyTime (fun u => play f (j u) (k u)) e EAns :=
  hf.comp (hk.snd'.prod (task_time hj hk.fst'))

theorem register_time {p : α → State} {z : α → Pair} {b : α → Bank}
    (hp : ComputableInPolyTime p e ES) (hz : ComputableInPolyTime z e EP)
    (hb : ComputableInPolyTime b e EBank) :
    ComputableInPolyTime (fun u => register (p u) (z u) (b u)) e EBank := by
  have hh := hangingSet_time hp.fst' (parcel_time.comp hp) (center_time.comp hp) hz
  refine ComputableInPolyTime.ite (encC:=encBool) ?_ (cons' (hh.prod hz) hb) hb
  have ho := order_time.comp hp.fst'.snd'
  unfold EP at hz
  fun_prop

theorem advance_time (hf : ComputableInPolyTime f EIS EAns) :
    ComputableInPolyTime (fun t : (Job × Tick) × ℕ => advance f t.1.1 t.1.2 t.2)
    (encPair (encPair EJob ETick) encUnary) ETick := by
  have hj := (fst (encPair EJob ETick) encUnary).fst'
  have ha := (fst (encPair EJob ETick) encUnary).snd'
  have hk := stamp_time hj ha
  have hx := play_time hf hj hk
  exact ComputableInPolyTime.ite ((listIsEmpty' _).comp ha.fst') ha
    ((off_time ha.fst' hx.fst').prod ((register_time (task_time hj ha.fst') hx.snd'.snd'.snd'
      ha.snd'.fst').prod (cons' hk ha.snd'.snd')))

theorem init_time : ComputableInPolyTime init EJob ETick :=
  (avoid_time (pieces_time (fst EI encUnary).snd') (snd _ _)).prod (const ([],[]))

end Poly.Layout.Dispatch
