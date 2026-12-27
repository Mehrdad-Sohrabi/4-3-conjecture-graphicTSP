import Poly.PruneLocalSpec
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

variable {f : TrimTest}

def chosenLocal (f : TrimTest) (j : Job) (w : Solution) (i : ℕ) :=
  (pruneOptions f j w i).headD (0,0,0)

theorem prune_has {j : Job} {i : ℕ} (hi : i ∈ pruneNames f j w) :
    chosenLocal f j w i ∈ pruneOptions f j w i := by
  have hn := (List.mem_filter.mp hi).2
  unfold chosenLocal
  cases he : pruneOptions f j w i with
  | nil => simp [he] at hn
  | cons => simp

theorem prune_drop (h : Recorded d C) (hw : Written d C X w) {e : X.Wire}
    (he : ((encoding h hw).idx e).val ∈ pruneAll f (job d C r) w) :
    C.owner (X.a e) = C.owner (X.b e) ∧
    name d C (C.owner (X.a e)) ∈ pruneNames f (job d C r) w := by
  obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp he
  obtain ⟨k,rfl⟩ := prune_named h hi
  obtain ⟨ha,hb⟩ := localDrop_inside h hw hi'
  exact ⟨ha.trans hb.symm,by rw [ha];exact hi⟩

private theorem prune_at_of_owner {A : ℕ → List ℕ} {M : List ℕ} {x i : ℕ} (hi : i ∈ M)
    (ho : ∀ j ∈ M, x ∈ A j → j = i) :
    x ∈ M.flatMap A ↔ x ∈ A i := by
  constructor
  · intro h
    obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp h
    exact ho j hj hx ▸ hx
  exact fun h => List.mem_flatMap.mpr ⟨_,hi,h⟩

theorem prune_touch (h : Recorded d C) (hw : Written d C X w)
    (hk : name d C k ∈ pruneNames f (job d C r) w)
    (e : X.Wire) (he : X.a e ∈ fiber k ∨ X.b e ∈ fiber k) :
    ((encoding h hw).idx e).val ∈ pruneAll f (job d C r) w ↔
    ((encoding h hw).idx e).val ∈ localDrop (job d C r) w (name d C k)
      (chosenLocal f (job d C r) w (name d C k)) := by
  refine prune_at_of_owner (A:=fun i => localDrop (job d C r) w i
    (chosenLocal f (job d C r) w i)) hk ?_
  intro i hi hi'
  obtain ⟨t,ht⟩ := prune_named h hi
  rw [← ht] at hi' ⊢
  obtain ⟨ha,hb⟩ := localDrop_inside h hw hi'
  exact congrArg (name d C) (he.elim
    (fun h => ha.symm.trans (mem_fiber.mp h)) (fun h => hb.symm.trans (mem_fiber.mp h)))

theorem prune_match (h : Recorded d C) (hw : Written d C X w)
    (hk : name d C k ∈ pruneNames f (job d C r) w) :
    let j := job d C r
    let i := name d C k
    let H := room j.1 i
    ∃ s ∈ skips3 H, Cut.Strong (cut3 H s) 2 ∧ f j w i (localDrop j w i s) = true ∧
      ∀ e : X.Wire, X.a e ∈ fiber k ∨ X.b e ∈ fiber k →
        (((encoding h hw).idx e).val ∈ pruneAll f j w ↔
          ((encoding h hw).idx e).val ∈ localDrop j w i s) := by
  intro j i H
  obtain ⟨hs,hc,ht⟩ := (pruneOptions_iff h).mp (prune_has hk)
  exact ⟨_,hs,hc,ht,prune_touch h hw hk⟩

end Poly.Layout.Physical.Remote
