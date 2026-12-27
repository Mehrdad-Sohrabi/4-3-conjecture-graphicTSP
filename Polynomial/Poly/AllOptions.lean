import Poly.SheetOfferBase
import Poly.RedRunLeafPlan
import Poly.RedRunStageBase
import Poly.RedRunStageTicket
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

namespace All

abbrev Offer := Trio × ℕ × List Sheet
abbrev EOffer := encPair ETrio (encPair encUnary (encList ESheet))

def proposals (j : Job) (w : Solution) (i : ℕ) : List Offer :=
  (skips3 (room j.1 i)).flatMap fun s =>
    (Remote.Offer.menu j w i (localDrop j w i s)).flatMap fun L =>
      [(s,0,L),(s,1,L),(s,2,L),(s,3,L)]

def accepted (j : Job) (w : Solution) (i : ℕ) (o : Offer) :=
  let H := room j.1 i
  let D := localDrop j w i o.1
  let b := o.2.2.length
  let ok := pruneStrong (cut3 H o.1)
  (o.2.1 == 0 && ok && canTrimWith j w i D b) ||
    (o.2.1 == 1 && regionCheck j w i o.1 && canDualWith j w i D b) ||
    (o.2.1 == 2 && ok && canStage j w i D && o.2.2.isEmpty) ||
    (o.2.1 == 3 && ok && canLeaf j w i && o.2.2.isEmpty && o.1 == keepStage H)

def options (j : Job) (w : Solution) (i : ℕ) : List Offer :=
  (proposals j w i).filter (accepted j w i)

def chosen (j : Job) (w : Solution) (i : ℕ) :=
  (options j w i).headD ((0,0,0),0,[])

def selection (j : Job) (w : Solution) (i : ℕ) :=
  localDrop j w i (chosen j w i).1

def tickets (j : Job) (w : Solution) (i : ℕ) : Rows :=
  let o := chosen j w i
  let D := selection j w i
  if o.2.1 == 0 then localTickets j w D
  else if o.2.1 == 1 then dualTicketsWith j w i D o.2.2.length
  else if o.2.1 == 2 then stageTickets j w i D
  else leafRows j w i

def patches (j : Job) (w : Solution) (i : ℕ) :=
  let o := chosen j w i
  if o.2.1 == 3 then [leafAward j w i] else o.2.2

theorem chosen_mem {j : Job} {i : ℕ} (h : options j w i ≠ []) : chosen j w i ∈ options j w i := by
  unfold chosen
  cases he : options j w i with
  | nil => exact (h he).elim
  | cons a as => simp

theorem proposals_iff {j : Job} {i : ℕ} {o : Offer} :
    o ∈ proposals j w i ↔
    o.1 ∈ skips3 (room j.1 i) ∧ Remote.Offer.Pages j w i (localDrop j w i o.1) o.2.2 ∧
    (o.2.1 = 0 ∨ o.2.1 = 1 ∨ o.2.1 = 2 ∨ o.2.1 = 3) := by
  rcases o with ⟨s,m,L⟩
  simp only [proposals,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq,Remote.Offer.menu_iff]
  constructor
  · rintro ⟨t,ht,P,hP,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ <;>
      exact ⟨ht,hP,by simp⟩
  rintro ⟨ht,hP,hm⟩
  exact ⟨_,ht,_,hP,by simpa using hm⟩

set_option maxHeartbeats 1200000 in
theorem options_iff (h : Recorded d C) {o : Offer} :
    o ∈ options (job d C r) w (name d C k) ↔
    let j := job d C r
    let i := name d C k
    let H := room j.1 i
    let D := localDrop j w i o.1
    o.1 ∈ skips3 H ∧
    ((o.2.1 = 0 ∧ Cut.Strong (cut3 H o.1) 2 ∧ canTrimWith j w i D o.2.2.length = true ∧
      Remote.Offer.Pages j w i D o.2.2) ∨
     (o.2.1 = 1 ∧ regionCheck j w i o.1 = true ∧ canDualWith j w i D o.2.2.length = true ∧
      Remote.Offer.Pages j w i D o.2.2) ∨
     (o.2.1 = 2 ∧ Cut.Strong (cut3 H o.1) 2 ∧ canStage j w i D = true ∧ o.2.2 = []) ∨
     (o.2.1 = 3 ∧ Cut.Strong (cut3 H o.1) 2 ∧ canLeaf j w i = true ∧ o.2.2 = [] ∧ o.1 = keepStage H)) := by
  have hh : (room (job d C r).1 (name d C k)).WF := (room_inside h k).wf
  simp only [options,List.mem_filter,proposals_iff,accepted,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,List.isEmpty_iff,pruneStrong_iff (prune_wf hh o.1),and_assoc,or_assoc]
  constructor
  · rintro ⟨ht,hP,_,he⟩
    refine ⟨ht,?_⟩
    rcases he with ⟨a,b,c⟩|⟨a,b,c⟩|e|e
    · exact .inl ⟨a,b,c,hP⟩
    · exact .inr (.inl ⟨a,b,c,hP⟩)
    · exact .inr (.inr (.inl e))
    exact .inr (.inr (.inr e))
  rintro ⟨ht,he⟩
  rcases he with ⟨a,b,c,hP⟩|⟨a,b,c,hP⟩|e|e
  · exact ⟨ht,hP,.inl a,.inl ⟨a,b,c⟩⟩
  · exact ⟨ht,hP,.inr (.inl a),.inr (.inl ⟨a,b,c⟩)⟩
  · exact ⟨ht,by rw [e.2.2.2];exact Remote.Offer.empty _ _ _ _,.inr (.inr (.inl e.1)),.inr (.inr (.inl e))⟩
  exact ⟨ht,by rw [e.2.2.2.1];exact Remote.Offer.empty _ _ _ _,.inr (.inr (.inr e.1)),.inr (.inr (.inr e))⟩

end All
end Poly.Layout.Physical.Remote
