import Poly.AllCompute
import Poly.AllTime
import Poly.PatchedTime
import Poly.RemotePrunedMachine
import Poly.RelaySettle
import Poly.RelayRunTime

namespace Poly.Layout.Physical.Remote.All
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}

def trimLaw (j : Job) (w : Solution) :=
  prunedLaw j w (targets j w) (drops j w) (merged j w (redRows (j,w)))

def trimPick (j : Job) (w : Solution) (v : ℕ) (l : Wide.Law) :=
  (pick j w v l).filter fun i => !(pruneEligible j w).contains i

theorem trimPick_iff {j : Job} {v i : ℕ} :
    i ∈ trimPick j w v l ↔ i ∈ pick j w v l ∧ i ∉ pruneEligible j w := by
  simp only [trimPick,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]

def trimTask (j : Job) : Wide.Task :=
  let a := named j
  let w := layout a
  let l := trimLaw a w
  ((((j,w),l),flipList a w),trimPick a w j.2 l)

def trimPass (f : Desk → Station) (j : Job) :=
  let t := trimTask j
  Wide.Patched.run (panel f) catalog t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2

def trimTests (f : Desk → Station) (p : Layout.Input) :=
  (List.range (order p.2)).flatMap fun i => trimPass f (p,i)

variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution}
    {I : α → ℕ} {R : α → Rows}

theorem drops_time :
    ComputableInPolyTime (fun a : Job × Solution => drops a.1 a.2) EWJob EL := by
  have a := fst EWJob encUnary
  exact flatMapWithInput (f:=fun (p : Job × Solution) => selection p.1 p.2)
    pruneEligible_time (selection_time a.fst' a.snd' (snd _ _))

theorem catalog_time :
    ComputableInPolyTime catalog Wide.Patched.EIndex Wide.Patched.ESheets := by
  have a := fst EWJob encUnary
  have b := snd EWJob encUnary
  exact ComputableInPolyTime.ite (ComputableInPolyTime.contains (pruneEligible_time.comp a) b)
    (patches_time a.fst' a.snd' b) (const [])

theorem merged_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (ht : ComputableInPolyTime R e ER) :
    ComputableInPolyTime (fun x => merged (J x) (W x) (R x)) e ER := by
  let z := fst e encUnary
  let y := snd e encUnary
  have hd := hj.fst'.snd'
  have hi := leader_time (hd.comp z) y
  have h₂ := tickets_time (hj.comp z) (hw.comp z) hi
  have hu : ComputableInPolyTime (fun x => List.range (order (J x).1.2)) e EL := by
    have hm := order_time.comp hd
    unfold EL
    fun_prop
  apply distribute_time hd ((pruneEligible_time).comp (hj.prod hw)) _ ht
  exact mapWithInput (f:=fun x v =>
    row (tickets (J x) (W x) (leader (J x).1.2 v)) v)
      hu (row_time h₂ y)

theorem trimLaw_time {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution}
    (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol) :
    ComputableInPolyTime (fun a => trimLaw (J a) (W a)) e Wide.ELaw := by
  have ha := targets_time.comp (hj.prod hw)
  have hb := (drops_time).comp (hj.prod hw)
  have hc := redRows_time.comp (hj.prod hw)
  simp only [Function.comp_def] at ha hb hc
  have hm := merged_time hj hw hc
  unfold trimLaw
  exact prunedLaw_time hj hw ha hb hm

theorem trimPick_time {α : Type} {e : α ↪ List Bool}
    {J : α → Job} {W : α → Solution} {V : α → ℕ} {Z : α → Wide.Law}
    (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hv : ComputableInPolyTime V e encUnary) (hl : ComputableInPolyTime Z e Wide.ELaw) :
    ComputableInPolyTime (fun x => trimPick (J x) (W x) (V x) (Z x)) e EL := by
  have hc := (pruneEligible_time).comp (hj.prod hw)
  simp only [Function.comp_def] at hc
  unfold trimPick
  exact exclude (pick_time hj hw hv hl) hc
where
  exclude {α : Type} {e : α ↪ List Bool} {b t : α → List ℕ}
      (hb : ComputableInPolyTime b e EL) (ht : ComputableInPolyTime t e EL) :
      ComputableInPolyTime (fun x => (b x).filter fun i => !(t x).contains i) e EL := by
    unfold EL at *
    fun_prop


theorem trimTask_time :
    ComputableInPolyTime trimTask EJob Wide.ETask := by
  have hj : ComputableInPolyTime (fun j : Job => j) EJob EJob := id'
  have hw := layout_time.comp named_time
  have ha := named_time.prod hw
  have hl := trimLaw_time named_time hw
  have ht := trimPick_time named_time hw hj.snd' hl
  exact (((hj.prod hw).prod hl).prod (flip_time.comp ha)).prod ht

theorem trimTests_time (hf : ComputableInPolyTime f EDesk Weave.ES) :
    ComputableInPolyTime (trimTests f) EI encMasks := by
  have hh := (Wide.Patched.run_time (ArcHost.augment_time hf) catalog_time).comp trimTask_time
  simp only [Function.comp_def] at hh
  have hb : ComputableInPolyTime (trimPass f) EJob encMasks := hh
  refine flatMapWithInput (f:=fun p : Layout.Input => fun i => trimPass f (p,i))
    (list:=fun p : Layout.Input => List.range (order p.2)) ?_
    hb
  fun_prop

theorem trim_tried (h : Recorded d C) (v : Fin n) (hv : C.owner v = r) (he : w = layout (job d C r))
    (hb : Bounds C (Wide.Patched.run (panel f) catalog ((graphInput G,d),v.val) w
      (trimLaw (job d C r) w) (flipList (job d C r) w)
      (trimPick (job d C r) w v.val (trimLaw (job d C r) w)))) :
    Bounds C (trimTests f (graphInput G,d)) := by
  have hq : named ((graphInput G,d),v.val) = job d C r := by rw [named,job,←hv,name_owner h]
  subst w
  refine more hb ?_
  intro x hx
  refine List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr (by rw [order_eq h]; exact v.isLt),?_⟩
  simp only [trimPass,trimTask,hq]
  exact hx

end Poly.Layout.Physical.Remote.All
