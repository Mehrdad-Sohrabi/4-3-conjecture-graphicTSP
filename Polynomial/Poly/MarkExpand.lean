import Poly.MarkPaint

/-! # Expanding each oriented virtual star in polynomial time

In each component a flipped spoke, if present, provides the exit. Its
physical key gives both the outside vertex and interior root. Otherwise
the fixed hub and anchor give those vertices. The unflipped spokes
enter through their own pins. The flipped spoke uses the anchor to
enter the component from the hub.

To build the interior tree, run the same rooted growth routine as for
the trunk, this time with an empty prescribed forest. Keep the ancestor
closure of the entrance pins, including roots of used components. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical


abbrev Vote := Pair × Bool
abbrev Slate := List Vote
abbrev Batch := Rows × List ℕ × Wood × Slate
abbrev EVote := encPair EP encBool
abbrev EBatch := encPair ER (encPair EL (encPair EW Ballot.EO))

def onTree (p : Batch) (b : Vote) := p.2.2.1.2.2.contains b.1.2
def home (p : Batch) (i : ℕ) := centerAt p.1 p.2.1 p.2.2.1 i
def region (p : Batch) (i : ℕ) := groupAt p.1 p.2.1 p.2.2.1 i
def away (p : Batch) := remote p.2.1 p.2.2.1

def landingKey (p : Batch) (b : Vote) :=
  if b.2 then b.1 else home p b.1.2

def treeArcs (w : Wood) :=
  (avoid w.2.2 w.1).map fun i => (i,childOf w i)

def straight (p : Batch) : List Pair :=
  (p.2.2.2.filter (onTree p)).map fun b => if b.2 then b.1 else (b.1.2,b.1.1)

def entries (p : Batch) : List Pair :=
  (p.2.2.2.filter fun b => !(onTree p b)).map (landingKey p)

def reversed (p : Batch) (i : ℕ) : List Pair :=
  (p.2.2.2.filter fun b => !b.2 && (region p i).contains b.1.2).map Prod.fst

def leave (p : Batch) (i : ℕ) : Pair := (reversed p i).headD (home p i)

def settings (p : Batch) (i : ℕ) : Growth.Data :=
  ((p.1,[],(leave p i).2),region p i)

def parent (p : Batch) (i : ℕ) := Growth.parent (settings p i) i

def routes (p : Batch) : Rows := (List.range p.1.length).map fun i => [parent p i]

def used (p : Batch) (i : ℕ) :=
  (entries p).any fun e => (component (routes p) (away p) e.2).contains i

def escape (p : Batch) (i : ℕ) :=
  if i == (leave p i).2 then (leave p i).1 else parent p i

def internals (p : Batch) : List Pair :=
  ((away p).filter (used p)).map fun i => (i,escape p i)

def expand (p : Batch) :=
  (treeArcs p.2.2.1 ++ straight p) ++ (internals p ++ entries p)

def batch (p : Record × Result) : Batch :=
  (frameRows p.2,frameNames p.2,p.2.2.2.2,select p)

def augment (p : Record × Result) := expand (batch p)

variable {α : Type} {e : α ↪ List Bool} {p : α → Batch} {b : α → Vote} {i : α → ℕ}
    {w : α → Wood}

@[fun_prop] theorem onTree_time (hp : ComputableInPolyTime p e EBatch)
    (hb : ComputableInPolyTime b e EVote) :
    ComputableInPolyTime (fun x => onTree (p x) (b x)) e encBool := by
  unfold onTree
  fun_prop

@[fun_prop] theorem home_time (hp : ComputableInPolyTime p e EBatch)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => home (p x) (i x)) e EP :=
  centerAt_time hp.fst' hp.snd'.fst' hp.snd'.snd'.fst' hi

@[fun_prop] theorem region_time (hp : ComputableInPolyTime p e EBatch)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => region (p x) (i x)) e EL :=
  component_time hp.fst' (remote_time hp.snd'.fst' hp.snd'.snd'.fst') hi

@[fun_prop] theorem away_time (hp : ComputableInPolyTime p e EBatch) :
    ComputableInPolyTime (fun x => away (p x)) e EL :=
  remote_time hp.snd'.fst' hp.snd'.snd'.fst'

@[fun_prop] theorem landingKey_time (hp : ComputableInPolyTime p e EBatch)
    (hb : ComputableInPolyTime b e EVote) :
    ComputableInPolyTime (fun x => landingKey (p x) (b x)) e EP := by
  unfold landingKey
  fun_prop

@[fun_prop] theorem treeArcs_time (hw : ComputableInPolyTime w e EW) :
    ComputableInPolyTime (fun x => treeArcs (w x)) e EE := by
  unfold treeArcs EE EP
  fun_prop

@[fun_prop] theorem straight_time (hp : ComputableInPolyTime p e EBatch) :
    ComputableInPolyTime (fun x => straight (p x)) e EE := by
  unfold straight EE EP
  fun_prop

@[fun_prop] theorem entries_time (hp : ComputableInPolyTime p e EBatch) :
    ComputableInPolyTime (fun x => entries (p x)) e EE := by
  unfold entries EE
  fun_prop

@[fun_prop] theorem reversed_time (hp : ComputableInPolyTime p e EBatch)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => reversed (p x) (i x)) e EE := by
  unfold reversed EE
  fun_prop

@[fun_prop] theorem leave_time (hp : ComputableInPolyTime p e EBatch)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => leave (p x) (i x)) e EP := by
  unfold leave
  fun_prop

@[fun_prop] theorem settings_time (hp : ComputableInPolyTime p e EBatch)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => settings (p x) (i x)) e Growth.ED :=
  (hp.fst'.prod ((const []).prod (leave_time hp hi).snd')).prod (region_time hp hi)

@[fun_prop] theorem parent_time (hp : ComputableInPolyTime p e EBatch)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => parent (p x) (i x)) e encUnary :=
  Growth.parent_time (settings_time hp hi) hi

@[fun_prop] theorem routes_time (hp : ComputableInPolyTime p e EBatch) :
    ComputableInPolyTime (fun x => routes (p x)) e ER := by
  unfold routes ER EL
  fun_prop

@[fun_prop] theorem used_time (hp : ComputableInPolyTime p e EBatch)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => used (p x) (i x)) e encBool := by
  unfold used
  fun_prop

@[fun_prop] theorem escape_time (hp : ComputableInPolyTime p e EBatch)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => escape (p x) (i x)) e encUnary := by
  unfold escape
  fun_prop

theorem internals_time : ComputableInPolyTime internals EBatch EE := by
  have h : ComputableInPolyTime (fun p : Batch => p) EBatch EBatch := id'
  unfold internals EE EP
  fun_prop

theorem expand_time : ComputableInPolyTime expand EBatch EE := by
  have h : ComputableInPolyTime (fun p : Batch => p) EBatch EBatch := id'
  exact (listAppend _).comp (((listAppend _).comp
    ((treeArcs_time h.snd'.snd'.fst').prod (straight_time h))).prod
    ((listAppend _).comp (internals_time.prod (entries_time h))))

theorem batch_time : ComputableInPolyTime batch (encPair ERecord EX) EBatch := by
  have h := snd ERecord EX
  exact h.fst'.snd'.snd'.snd'.snd'.snd'.fst'.prod
    (h.fst'.snd'.snd'.snd'.fst'.prod (h.snd'.snd'.snd'.prod select_time))

theorem augment_time : ComputableInPolyTime augment (encPair ERecord EX) EE :=
  expand_time.comp batch_time

theorem augment_machine : RunsInPolyTime (encPair ERecord EX) EE augment :=
  runsInPolyTime_of_computableInPolyTime augment_time

end Poly.Layout.Mark
