import Poly.LayoutLoad

/-! # Computing the outside forest parent, marks, full tree and pruned tree -/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def crossings (d : Record) (s : List ℕ) :=
  (pieces d).filter fun y => !(s.contains y) && s.any fun x => (row (forest d) x).contains y

def seed (d : Record) (s : List ℕ) (o : ℕ) := (crossings d s).headD o

def marks (f : Frame) :=
  (f.2.1.filter fun i => f.2.2.2.2.2.2.contains i).map fun i => i+2

def source (p : Input) (f : Frame) (r : ℕ) : Growth.Data :=
  let A := f.2.2.2.2.2.1
  ((A,rods p f.1 A r,0),f.2.2.2.1)

def orient (p : Input) (f : Frame) (r : ℕ) :=
  directed (Growth.sweep (source p f r)) 1 ((marks f).headD 0)

abbrev Result := Frame × ℕ × Wood × Wood
abbrev EX := encPair EF (encPair encUnary (encPair EW EW))

def run (p : State) : Result :=
  let f := stage p
  let r := seed p.1.2 f.1 p.2.1
  let w := orient p.1 f r
  (f,r,w,pruning w (marks f))

variable {α : Type} {e : α ↪ List Bool} {a : α → Record}
    {p : α → Input} {s : α → List ℕ} {f : α → Frame} {r : α → ℕ}

@[fun_prop] theorem seed_time (ha : ComputableInPolyTime a e ERecord)
    (hs : ComputableInPolyTime s e EL) (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun t => seed (a t) (s t) (r t)) e encUnary := by
  have hf := forest_time.comp ha
  unfold seed crossings
  fun_prop

@[fun_prop] theorem marks_time (hf : ComputableInPolyTime f e EF) :
    ComputableInPolyTime (fun t => marks (f t)) e EL := by
  unfold marks EL
  fun_prop

@[fun_prop] theorem source_time (hp : ComputableInPolyTime p e EI)
    (hf : ComputableInPolyTime f e EF) (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun t => source (p t) (f t) (r t)) e Growth.ED := by
  have ha := hf.snd'.snd'.snd'.snd'.snd'.fst'
  exact (ha.prod ((rods_time hp hf.fst' ha hr).prod (const 0))).prod hf.snd'.snd'.snd'.fst'

theorem orient_time (hp : ComputableInPolyTime p e EI)
    (hf : ComputableInPolyTime f e EF) (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun t => orient (p t) (f t) (r t)) e EW :=
  directed_time (Growth.sweep_time.comp (source_time hp hf hr)) (const 1)
    (listHeadDWithInput (marks_time hf) (const 0))

theorem run_time : ComputableInPolyTime run ES EX := by
  have h : ComputableInPolyTime (fun t : State => t.1) ES EI := fst _ _
  have hr := seed_time h.snd' stage_time.fst' (snd _ _).fst'
  have hw := orient_time h stage_time hr
  exact stage_time.prod (hr.prod (hw.prod (pruning_time hw (marks_time stage_time))))

theorem run_machine : RunsInPolyTime ES EX run := runsInPolyTime_of_computableInPolyTime run_time

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {r o x : C.Piece} {f : Frame}

theorem cross_mem (h : Recorded d C) (hs : s ⊆ pieces d) (j : C.Piece) :
    name d C j ∈ crossings d s ↔ j ∉ partSet d C s ∧
      ∃ i ∈ partSet d C s, (prescribed C.packing).Adj i j := by
  simp only [crossings,List.mem_filter,name_mem h,true_and,Bool.and_eq_true,List.any_eq_true,
    List.contains_iff_mem,partSet,in_decode]
  constructor
  · rintro ⟨hh,u,hu,he⟩
    obtain ⟨i,rfl⟩ := (mem_pieces h).mp (hs hu)
    exact ⟨by simpa using hh,i,hu,(forest_mem h _ _).mp he⟩
  rintro ⟨hh,i,hi,he⟩
  exact ⟨by simpa using hh,_,hi,(forest_mem h _ _).mpr he⟩

theorem seed_spec (h : Recorded d C) (hs : s ⊆ pieces d) (ho : name d C o ∉ s)
    (ht : Ear.Layer.Cross (prescribed C.packing) (partSet d C s) →
      ∃ r, Ear.SingleRoot (Separation.graph C.exterior) (partSet d C s) r) :
    ∃ r : C.Piece, seed d s (name d C o) = name d C r ∧
      Ear.SingleRoot (prescribed C.packing) (partSet d C s) r ∧
      (Ear.Layer.Cross (prescribed C.packing) (partSet d C s) →
        Ear.SingleRoot (Separation.graph C.exterior) (partSet d C s) r) := by
  have hf : prescribed C.packing ≤ Separation.graph C.exterior :=
    fun _ _ he => Ear.host_adj (graph_mono C.packing_host he)
  by_cases hc : Ear.Layer.Cross (prescribed C.packing) (partSet d C s)
  · obtain ⟨r,hr⟩ := ht hc
    obtain ⟨i,hi,j,hj,he⟩ := hc
    have hm := head_witness (name d C o) ⟨_,(cross_mem h hs j).mpr ⟨hj,i,hi,he⟩⟩
    obtain ⟨k,hk⟩ := (mem_pieces h).mp (List.mem_filter.mp hm).1
    obtain ⟨h₁,l,h₂,h₃⟩ := (cross_mem h hs k).mp (hk.symm ▸ hm)
    exact ⟨r,hk.symm.trans (congrArg (name d C) (hr.2 _ h₂ _ h₁ (hf h₃))),
      ⟨hr.1,fun _ hu _ hv hh => hr.2 _ hu _ hv (hf hh)⟩,fun _ => hr⟩
  have hn : crossings d s = [] := by
    by_contra hh
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hh
    obtain ⟨k,rfl⟩ := (mem_pieces h).mp (List.mem_filter.mp hv).1
    obtain ⟨hk,i,hi,he⟩ := (cross_mem h hs k).mp hv
    exact hc ⟨i,hi,k,hk,he⟩
  exact ⟨o,by simp [seed,hn],⟨mt in_decode.mp ho,fun _ hi _ hj he =>
    (hc ⟨_,hi,_,hj,he⟩).elim⟩,fun hh => (hc hh).elim⟩

end Poly.Layout
