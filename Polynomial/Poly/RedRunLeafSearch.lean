import Poly.RedRunLeafPass

/-! # Searching over the joint list of stages and terminal patches -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore


namespace LeafSearch
open Mandate.Staged
abbrev Entry := Quadruple × Sheet
abbrev EEntry := encPair EQuadruple ESheet
abbrev Test := Job → Solution → ℕ → Quadruple → Sheet → Bool
abbrev Time (f : Test) := ComputableInPolyTime
  (fun a : (Job × Solution) × ℕ × Entry => f a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2)
  (encPair (encPair EJob ESol) (encPair encUnary EEntry)) encBool

def candidates (j : Job) (w : Solution) (k : ℕ) :=
  (leafOffers j w k).flatMap fun z => (leafSheets j.1 w k).map fun u => (z,u)

def bids (f : Test) (j : Job) (w : Solution) (k : ℕ) :=
  (candidates j w k).filter fun e => f j w k e.1 e.2

def result (f : Test) (j : Job) (w : Solution) (k : ℕ) :=
  (bids f j w k).headD ((0,0,0,0),(([],0,0),[],[]))

def ok (f : Test) (j : Job) (w : Solution) (k : ℕ) :=
  k != j.2 && !(bids f j w k).isEmpty

theorem member {f : Test} {j : Job} {w : Solution} {k : ℕ} {e : Entry} :
    e ∈ bids f j w k ↔ e.1 ∈ leafOffers j w k ∧ e.2 ∈ leafSheets j.1 w k ∧ f j w k e.1 e.2 = true := by
  rcases e with ⟨z,u⟩
  simp [bids,candidates,and_assoc]

variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution}
    {I : α → ℕ} {f : Test}

set_option maxHeartbeats 1200000 in
theorem candidates_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => candidates (J a) (W a) (I a)) e (encList EEntry) := by
  have hs := leafSheets_time.comp ((hj.fst'.prod hw).prod hi)
  refine flatMapWithInput (f:=fun a z => (leafSheets (J a).1 (W a) (I a)).map fun u => (z,u))
    (leafOffers_time hj hw hi) ?_
  refine mapWithInput (f:=fun (a : α × Quadruple) (u : Sheet) => (a.2,u)) (hs.comp (fst e EQuadruple)) ?_
  exact (fst _ _).snd'.prod (snd _ _)

set_option maxHeartbeats 1200000 in
theorem bids_time (hf : Time f) (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => bids f (J a) (W a) (I a)) e (encList EEntry) := by
  have g := fst e EEntry
  exact filterWithInput (test:=fun a (u : Entry) => f (J a) (W a) (I a) u.1 u.2) (candidates_time hj hw hi)
    (hf.comp (((hj.prod hw).comp g).prod ((hi.comp g).prod (snd _ _))))

theorem result_time (hf : Time f) (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => result f (J a) (W a) (I a)) e EEntry :=
  headD' ((0,0,0,0),(([],0,0),[],[])) (bids_time hf hj hw hi)

theorem ok_time (hf : Time f) (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => ok f (J a) (W a) (I a)) e encBool := by
  have h := bids_time hf hj hw hi
  unfold ok
  fun_prop

end LeafSearch
end Poly.Layout.Physical.Remote
