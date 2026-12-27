import Poly.RemotePrunedMove
import Poly.RemotePrunedRestore

/-! Simultaneous restoration commutes with suppressing inactive positions
outside the redirected members. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Weave.Hybrid Poly.Coupling.Stack Poly.Coupling.Stack.Bits

variable {p : Coupling.Law (List Bool)} {f : List Bool → List Bool}
    {h : Recorded d C} {hw : Written d C X w} {ho : Downward X} {hL : Oriented h hw r S L}

variable {D : List ℕ} {Q : Rows}

theorem pruned_reconstitute {F : C.Piece → Idx p → X.Wire → Bool}
    (hp : ∀ v, P v ⊆ inc X.a X.b v)
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hz : Outer.Pruned.Spec (code ho hL) D (req L P) p)
    (hf : ∀ x, (f x).length = (graph (graphInput G,d) w.1).edges.length)
    (hm : ∀ k e, X.a e ∈ fiber k → ((encoding h hw).idx e).val ∉ D → Circle.Marginal (weight p) (fun i => F k i e) (2/3))
    (he : ∀ k i v, v ∈ fiber k →
      (Even (Accounts.marks X.a X.b (fiber k) (F k i) v) ↔
        Even (Redirect.across X X.a v ((encoding h hw).row p i))))
    (hF : ∀ k, L k = none → F k = (encoding h hw).row p)
    (hb : ∀ i, (fun e => (f (state p i)).getD ((encoding h hw).idx e).val false) =
      Batch.restore (X:=X) ((encoding h hw).row p) F i) :
    Outer.Pruned.Spec (encoding h hw) D (recovered L P) (p.map f) := by
  refine move_pruned hz.valid hf hb hz.positive hz.unit (Batch.even_restore he) ?_ ?_ ?_ ?_
  · intro i v hv
    obtain ⟨hs,ht⟩ := pruned_rec_bits hp hF (v:=v) (card_pos.mp (by omega))
    obtain ⟨e,he,hb'⟩ := hz.hits i v (by rw [←hs,hv])
    rw [←hs] at he
    exact ⟨e,he,(ht _ he i).trans hb'⟩
  · intro v hv
    obtain ⟨hs,ht⟩ := pruned_rec_bits hp hF hv
    have hh := hz.frequencies v (hs ▸ hv)
    rw [←hs] at hh
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hh
    have hfl : flag (recovered L P v) (Batch.restore (X:=X) ((encoding h hw).row p) F i) =
        flag (recovered L P v) ((encoding h hw).row p i) := by
      unfold flag
      have hz' : (recovered L P v).filter (fun e => Batch.restore (X:=X) ((encoding h hw).row p) F i e) =
          (recovered L P v).filter (fun e => (encoding h hw).row p i e) := by
        apply filter_congr
        intro e he
        rw [ht e he i]
      rw [hz']
    rw [hfl]
    rfl

  · intro i e he
    have hm : L (part C.packing (X.a e)) = none := hd e he
    unfold Batch.restore
    rw [hF _ hm]
    simpa only [rows ho hL,ite_self] using hz.off i e he
  intro e he
  by_cases hs : part C.packing (X.a e) = part C.packing (X.b e)
  · simpa only [Batch.restore,ite_eq_left hs] using
      (show (∑ i, if F (part C.packing (X.a e)) i e then weight p i else 0) = 2 / 3 from
        hm _ e (mem_fiber.mpr rfl) he)
  simp only [Batch.restore,ite_eq_right hs]
  exact hz.marginal e he

theorem recover_pruned (hq : Outer.Requests (code ho hL) Q (req L P))
    (hp : ∀ v, P v ⊆ inc X.a X.b v)
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hz : Outer.Pruned.Spec (code ho hL) D (req L P) p) :
    Outer.Pruned.Spec (encoding h hw) D (recovered L P)
      (p.map (mask (job d C r) w S Q)) := by
  obtain ⟨F,h₁,h₂,h₃,h₄⟩ := pruned_restored ho hL hq hd hz
  exact pruned_reconstitute hp hd hz (mask_length _ _ _ _) h₁ h₂ h₃ h₄

end Poly.Layout.Physical.Remote
