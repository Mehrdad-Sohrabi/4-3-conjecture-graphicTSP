import Poly.DualRunSkip
import Poly.DualRunBid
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
open Gap.Source Gap.Slots Gap.Links Gap.Circle.Stem
open Gap.Labelled
variable {p q c : ↥(fiber k)} {s : Trio}

theorem red_sinks (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hl : X.LinkedExits k) (hu : ExitShape X r k p q)
    (hq : (Missing.ports X.a X.b (fiber k) q.val).card = 1) (hk : k ≠ r)
    (hr : RedSinks X k p q) :
    let j := job d C r
    let i := name d C k
    ∃ s ∈ skips3 (room j.1 i), regionCheck j w i s = true ∧
      (canDual j w i (localDrop j w i s) = true ∨
       (localDrop j w i s = [] ∧ canDualWith j w i [] 1 = true ∧ ∃ U, RedPatch X k p q U)) := by
  intro j i
  obtain ⟨J,hJ,hR,c,hc,hz⟩ := hr
  obtain ⟨hp,hq'⟩ := shape_pins hu hq hk
  have keep (s) (hs : Region (subGraph d C k s) p q) : regionCheck j w i s = true :=
    (regionCheck_iff h hw (ho k)).mpr ⟨p,q,hs,hp,hq'⟩
  rcases hz with hx|hz
  · obtain ⟨s,hs,hg,hd⟩ := region_skip h hJ hR hx
    exact ⟨s,hs,keep _ hg,.inl (canDual_of_order h hw ho hl hu hc hq hk hg (.inl hd))⟩
  obtain ⟨s,hs,he,hd⟩ := region_full h w r k
  have hg : Region (subGraph d C k s) p q := by rw [he];exact region_up hR hJ le_rfl
  refine ⟨s,hs,keep _ hg,?_⟩
  rcases hz with hz|hz
  · exact .inl (canDual_of_order h hw ho hl hu hc hq hk hg (.inr hz))
  have ht := canDual_of_order_with h hw ho hl hu hc hq hk hg (z:=1) (.inr (by omega))
  rw [hd] at ht
  exact .inr ⟨hd,ht,hz⟩

end Poly.Layout.Physical.Remote
