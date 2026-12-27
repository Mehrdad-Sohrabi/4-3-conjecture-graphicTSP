import Poly.LPEncoded
import GraphicTSP.Found.PolyTime.Basic
import GraphicTSP.PolyTime

/-!
A multi-tape implementation of adaptive threshold selection. The input is
one system of inequalities and a list of groups. For each group, choose
the first feasible extension of the system and keep it permanently.
Every tested extension is an actual integer row with a unary tag.
-/
namespace Poly.Face.Adaptive
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity

abbrev Instance := ℕ × List LinearInequality
abbrev Check := Instance → Bool
abbrev Trial := ℕ × LinearInequality
abbrev Chosen := List Trial
abbrev Batch := Trial × List Trial
abbrev Input := Instance × List Batch
abbrev Step := (Instance × Chosen) × Batch
abbrev ET := encPair encUnary encLinearInequality
abbrev ES := encList ET
abbrev EB := encPair ET ES
abbrev EI := encPair feasibilityInput (encList EB)
abbrev EP := encPair (encPair feasibilityInput ES) EB

def attempt (base : Instance) (s : Chosen) (t : Trial) : Instance :=
  (base.1, base.2 ++ (t::s).map Prod.snd)

def chooseTrial (check : Check) (base : Instance) (s : Chosen) (group : Batch) : Trial :=
  (group.2.find? (fun r => check (attempt base s r))).getD group.1

def advance (check : Check) (base : Instance) (s : Chosen) (group : Batch) : Chosen :=
  chooseTrial check base s group :: s

def run (check : Check) (x : Input) : Chosen :=
  x.2.foldl (advance check x.1) []

theorem trial_time :
    ComputableInPolyTime (fun p : Step × Trial =>
      attempt p.1.1.1 p.1.1.2 p.2) (encPair EP ET) feasibilityInput := by
  unfold EP ET EB ES feasibilityInput LPFeasibility.encSystem attempt
  polytime

theorem step_time {f : Check} (hf : ComputableInPolyTime f feasibilityInput encBool) :
    ComputableInPolyTime (fun p : Step => advance f p.1.1 p.1.2 p.2) EP ES := by
  have hh := findWithInput
    (test := fun p : Step => fun t : Trial => f (attempt p.1.1 p.1.2 t))
    ((snd (encPair feasibilityInput ES) EB).snd') (hf.comp trial_time)
  have ht := optionGetDWithInput hh ((snd (encPair feasibilityInput ES) EB).fst')
  exact (cons ET).comp (ht.prod ((fst (encPair feasibilityInput ES) EB).snd'))

theorem winner_size (f : Check) (base : Instance) (s : Chosen) (g : Batch) :
    (ET (chooseTrial f base s g)).length ≤ (EB g).length := by
  unfold chooseTrial
  cases h : g.2.find? _ with
  | none => exact length_le_encPair_left _ _ _
  | some z =>
    exact (length_le_encList_of_mem ET (List.mem_of_find?_eq_some h)).trans
      (length_le_encPair_right ET ES g)

theorem run_time {f : Check} (hf : ComputableInPolyTime f feasibilityInput encBool) :
    ComputableInPolyTime (run f) EI ES := by
  refine foldl_bounded (step:=advance f) (fst feasibilityInput (encList EB))
    (snd _ _) (const []) (step_time hf)
    (fun _ groups s => (ES s).length ≤ (encList EB groups).length)
    (fun _ => le_rfl) ?_ 1 1 ?_
  · intro x groups s g _ h
    have hh := winner_size f x.1 s g
    unfold advance ES
    rw [encList_cons, List.length_append,length_frame,encList_append,List.length_append,
      encList_cons,List.length_append,length_frame]
    unfold ES at h
    omega
  intro x groups s hp h
  have hlen : (encList EB groups).length ≤ (encList EB x.2).length := by
    obtain ⟨rest,hr⟩ := hp
    rw [← hr,encList_append,List.length_append]
    omega
  have hbound := length_le_encPair_right feasibilityInput (encList EB) x
  simp only [pow_one,one_mul]
  exact h.trans (hlen.trans (hbound.trans (Nat.le_succ _)))

end Poly.Face.Adaptive
