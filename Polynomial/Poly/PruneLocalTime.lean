import Poly.PruneLocalData
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}


variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution}
    {I : α → ℕ} {s : α → Trio} {f : TrimTest}

theorem localDrop_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary)
    (hs : ComputableInPolyTime s e ETrio) :
    ComputableInPolyTime (fun a => localDrop (J a) (W a) (I a) (s a)) e EL := by
  have hg := Physical.graph_time.comp (hj.fst'.prod hw.fst')
  have hr := room_time.comp (hj.fst'.prod hi)
  exact local_time hg hr hs
where
  local_time {K H : α → MGraph} (hk : ComputableInPolyTime K e encMGraph)
      (hh : ComputableInPolyTime H e encMGraph) (hs : ComputableInPolyTime s e ETrio) :
      ComputableInPolyTime (fun a => (Outer.indices (K a)).filter fun u =>
        (H a).edges.contains ((K a).endsN u) &&
        !(cut3 (H a) (s a)).edges.contains ((K a).endsN u)) e EL := by
    unfold Outer.indices MGraph.endsN EL
    polytime

theorem pruneOptions_time (hf : TrimTime f) (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => pruneOptions f (J a) (W a) (I a)) e (encList ETrio) := by
  have hr := room_time.comp (hj.fst'.prod hi)
  have u := fst e ETrio
  have g := pruneStrong_time (pruneCut_time (hr.comp u) (snd e ETrio))
  have hd := localDrop_time (hj.comp u) (hw.comp u) (hi.comp u) (snd e ETrio)
  have hc := hf.comp (((hj.prod hw).comp u).prod ((hi.comp u).prod hd))
  exact filterWithInput (test:=fun a s => pruneStrong (cut3 (room (J a).1 (I a)) s) &&
    f (J a) (W a) (I a) (localDrop (J a) (W a) (I a) s)) (skips3_time.comp hr)
    (bool_and' g hc)

theorem pruneNames_time (hf : TrimTime f) :
    ComputableInPolyTime (fun a : Job × Solution => pruneNames f a.1 a.2) EWJob EL := by
  have a := fst EWJob encUnary
  have h := pruneOptions_time hf a.fst' a.snd' (snd _ _)
  exact filterWithInput (test:=fun (p : Job × Solution) i => !(pruneOptions f p.1 p.2 i).isEmpty)
    pruneEligible_time (Poly.Plain.bnot_time (isEmpty' h))

theorem pruneAll_time (hf : TrimTime f) :
    ComputableInPolyTime (fun a : Job × Solution => pruneAll f a.1 a.2) EWJob EL := by
  have a := fst EWJob encUnary
  have h := pruneOptions_time hf a.fst' a.snd' (snd _ _)
  exact flatMapWithInput (f:=fun (p : Job × Solution) i =>
    localDrop p.1 p.2 i ((pruneOptions f p.1 p.2 i).headD (0,0,0))) (pruneNames_time hf)
    (localDrop_time a.fst' a.snd' (snd _ _) (headD' (0,0,0) h))

end Poly.Layout.Physical.Remote
