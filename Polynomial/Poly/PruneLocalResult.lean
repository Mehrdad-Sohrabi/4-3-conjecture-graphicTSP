import Poly.PruneLocalTime
import Poly.PruneLocalMatch
import Poly.PruneLocalEdges
import Poly.PruneBridgeConnected
import Poly.PruneBridgeStrong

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

theorem prune_survive (h : Recorded d C) (hw : Written d C X w)
    (hk : name d C k ∈ pruneNames f (job d C r) w) :
    ∃ s ∈ skips3 (room (graphInput G,d) (name d C k)),
      Shore.ConnectedOn (subGraph d C k s) univ 2 ∧
      f (job d C r) w (name d C k) (localDrop (job d C r) w (name d C k) s) = true ∧
      ∀ x y : ↥(fiber k), (subGraph d C k s).Adj x y ↔
        ∃ i, ((encoding h hw).idx i).val ∉ pruneAll f (job d C r) w ∧
          ((X.a i = x.val ∧ X.b i = y.val) ∨ (X.a i = y.val ∧ X.b i = x.val)) := by
  obtain ⟨s,hs,hc,ht,hm⟩ := prune_match h hw hk
  refine ⟨s,hs,(sub_strong h k s).mp hc,ht,?_⟩
  intro x y
  rw [sub_live h hw r]
  apply exists_congr
  intro i
  apply and_congr_left
  intro hi
  have ha : X.a i ∈ fiber k :=
    hi.elim (fun h => h.1.symm ▸ x.property) (fun h => h.1.symm ▸ y.property)
  exact not_congr (hm i (.inl ha)).symm

theorem prune_bypass (h : Recorded d C) (hw : Written d C X w) (f : TrimTest) (r : C.Piece) :
    Bypass h hw (pruneAll f (job d C r) w) := by
  refine by_connected (fun e he => (prune_drop h hw he).1) ?_
  intro e he
  obtain ⟨s,hs,hc,ht,hm⟩ := prune_survive h hw (prune_drop h hw he).2
  exact ⟨_,hc,fun x y => (hm x y).mp⟩

end Poly.Layout.Physical.Remote
