import Poly.UnlockPrism
import Poly.UnlockAutomatic
import Poly.UnlockValidate

/-! # A polynomial list, followed by one checked selection -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost

def pairs (A : Rows) :=
  (List.range A.length).flatMap fun i => (List.range A.length).map fun j => (i,j)
def guesses (A : Rows) :=
  (pairs A).flatMap fun u => (pairs A).map fun v => (u,v)
def sub (r : Route) (e : Edge) :=
  omitEdge (omitEdge r.1 r.2.1 e.1) r.2.2 e.2
def attemptWith (f : Route → Trim.Pair) (r : Route) (e : Edge) := f (sub r e,r.2)
abbrev attempt := attemptWith trial
def primary (r : Route) :=
  trial r :: ((pairs r.1).map (attempt r) ++ (guesses r.1).map (prism r))
def rev (r : Route) : Route := (r.1,r.2.2,r.2.1)
def search (r : Route) := primary r ++ primary (rev r)
def run (r : Route) := choose (r,search r)

abbrev EM := encList EP

theorem pairs_time : ComputableInPolyTime pairs ER (encList encE) := by
  unfold pairs ER EL encE
  polytime

theorem guesses_time : ComputableInPolyTime guesses ER (encList EC) := by
  have h : ComputableInPolyTime (fun l : List Edge => l.flatMap fun u => l.map fun v => (u,v))
      (encList encE) (encList EC) := by unfold EC encE;polytime
  exact h.comp pairs_time

theorem sub_time : ComputableInPolyTime (fun p : Route × Edge => sub p.1 p.2)
    (encPair ERoute encE) ER := by
  unfold sub ERoute encE
  fun_prop

theorem attemptWith_time {f : Route → Trim.Pair} (hf : ComputableInPolyTime f ERoute EP) :
    ComputableInPolyTime (fun p : Route × Edge => attemptWith f p.1 p.2)
      (encPair ERoute encE) EP :=
  hf.comp (sub_time.prod (fst ERoute encE).snd')

theorem attempt_time : ComputableInPolyTime (fun p : Route × Edge => attempt p.1 p.2)
    (encPair ERoute encE) EP :=
  attemptWith_time trial_time

theorem primary_time : ComputableInPolyTime primary ERoute EM := by
  have ht := mapWithInput (f:=attempt) (pairs_time.comp (fst ER encE)) attempt_time
  have hp := mapWithInput (f:=prism) (guesses_time.comp (fst ER encE)) prism_time
  exact cons' trial_time ((listAppend _).comp (ht.prod hp))

theorem rev_time : ComputableInPolyTime rev ERoute ERoute := by unfold rev ERoute encE;polytime

theorem search_time : ComputableInPolyTime search ERoute EM :=
  (listAppend _).comp (primary_time.prod (primary_time.comp rev_time))

theorem run_time : ComputableInPolyTime run ERoute EP :=
  choose_time.comp (id'.prod search_time)

variable {n : ℕ} {A : Rows} {G H F : SimpleGraph (Fin n)}
    {p a x y : Fin n} {C : Finset (Fin n)}
open Gap Gap.Adaptive Gap.Slots Gap.Shore

theorem in_pairs (ha : Codes A G) (x y : Fin n) : (x.val,y.val) ∈ pairs A :=
  List.mem_flatMap.mpr ⟨x.val,List.mem_range.mpr (ha.1.symm ▸ x.isLt),
    List.mem_map.mpr ⟨y.val,List.mem_range.mpr (ha.1.symm ▸ y.isLt),rfl⟩⟩

theorem in_guesses (ha : Codes A G) (x b y c : Fin n) :
    ((x.val,b.val),y.val,c.val) ∈ guesses A :=
  List.mem_flatMap.mpr ⟨_,in_pairs ha x b,List.mem_map.mpr ⟨_,in_pairs ha y c,rfl⟩⟩

theorem sub_codes (ha : Codes A G) (p a x y : Fin n) :
    Codes (sub (A,p.val,a.val) (x.val,y.val)) (Lines.breakAt (Lines.breakAt G p x) a y) :=
  omit_codes (omit_codes ha p x) a y

theorem search_rev (r : Route) (z : Trim.Pair) : z ∈ search (rev r) ↔ z ∈ search r := by
  simp only [search, List.mem_append,show rev (rev r) = r from rfl,or_comm]

def Pass (A : Rows) (G : SimpleGraph (Fin n)) (p a : Fin n) : Prop :=
  ∃ z ∈ search (A,p.val,a.val), Good G p a z

theorem Pass.flip (h : Pass A G p a) : Pass A G a p := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,(search_rev (A,p.val,a.val) _).mpr hz,he.flip⟩

theorem Pass.finish (ha : Codes A G) (h : Pass A G p a) : Good G p a (run (A,p.val,a.val)) :=
  choose_spec ha h

theorem use_trial (ht : Good G p a (trial (A,p.val,a.val))) : Pass A G p a :=
  ⟨_,List.mem_append.mpr (.inl List.mem_cons_self),ht⟩

theorem use_trim (ha : Codes A G) (p a x y : Fin n)
    (ht : Good (Lines.breakAt (Lines.breakAt G p x) a y) p a
      (trial (sub (A,p.val,a.val) (x.val,y.val),p.val,a.val))) : Pass A G p a :=
  ⟨_,List.mem_append.mpr (.inl (List.mem_cons_of_mem _ (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨_,in_pairs ha x y,rfl⟩))))),
    ht.lift ((Shore.break_le _ _ _).trans (Shore.break_le _ _ _))⟩

theorem easy (ha : Codes A G) (h : TwoRings G p a C F) (he : Red.Easy G F p a) :
    Pass A G p a := by
  obtain ⟨x,y,H,_,_,t,he⟩ := he
  obtain ⟨E,inst,⟨P⟩⟩ := Red.chains_trim t h.sub h.distinct
  obtain ⟨X,hX⟩ := he E P
  obtain ⟨S,hs,hr⟩ := pull P hX
  have hH : H = Lines.breakAt (Lines.breakAt G p x) a y := by
    ext i j
    rw [t.edges]
    simp only [Lines.breakAt];tauto
  subst H
  apply use_trim ha p a x y
  exact trial_spec (sub_codes ha p a x y) t.red.2.1 (down h.sub t.red.1)
    h.distinct t.red.2.2.1 t.red.2.2.2 hs hr

theorem two (ha : Codes A G) (h : TwoRings G p a C F) : Pass A G p a := by
  by_cases hp : Red.Easy G F p a
  · exact easy ha h hp
  by_cases hq : Red.Easy G F a p
  · exact (easy ha h.rev hq).flip
  obtain ⟨x,b,y,c,hw⟩ := find_prism ha h ⟨Red.checked h hp,Red.checked h.rev hq⟩
  exact ⟨_,List.mem_append.mpr (.inl (List.mem_cons_of_mem _ (List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨_,in_guesses ha x b y c,rfl⟩))))),hw.weaken (by decide)⟩

theorem two_ring_machine :
    RunsInPolyTime ERoute EP run ∧
    ∀ {n : ℕ} {A : Rows} {G F : SimpleGraph (Fin n)} {C : Finset (Fin n)} {p a : Fin n},
      Codes A G → TwoRings G p a C F → Good G p a (run (A,p.val,a.val)) :=
  ⟨runsInPolyTime_of_computableInPolyTime run_time,fun ha h => Pass.finish ha (two ha h)⟩

end Poly.Unlock
