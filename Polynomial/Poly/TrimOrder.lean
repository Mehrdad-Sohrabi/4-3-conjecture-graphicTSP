import Poly.TrimTarget

namespace Poly.Layout.Physical.Remote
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
open Gap.Slots
variable {p q c : ↥(fiber k)} {s : Trio}

set_option maxHeartbeats 500000 in
theorem canTrim_of_order (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hy : Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2)
    (hn : 3 ≤ (fiber k).card) (hu : ExitShape X r k p q) (hc : RedCandidate X k p q c)
    (H : Finset (Fin n)) (hH : H ⊆ fiber k) (hcard : H.card ≤ C.allowance k)
    (hc₁ : c.val ∉ H → (neigh (subGraph d C k s) c).card = 2)
    (hq : p ≠ q → q.val ∉ H → (neigh (subGraph d C k s) q).card = 2) :
    canTrim (job d C r) w (name d C k) (localDrop (job d C r) w (name d C k) s) = true := by
  let D := localDrop (job d C r) w (name d C k) s
  have hd (e : X.Wire) (he : ¬ ((encoding h hw).idx e).val ∉ D) :
      X.a e ∈ fiber k ∧ X.b e ∈ fiber k := by
    obtain ⟨ha,hb⟩ := localDrop_inside h hw (not_not.mp he)
    exact ⟨mem_fiber.mpr ha,mem_fiber.mpr hb⟩
  have hm := sub_member h hw r k s hy hn
  have he := sub_exit h hw r k s hy hn
  have hh := same_ports h hw r k s
  apply (canTrim_iff h).mpr
  apply (liveTape h hw D).comparison (liveFits h hw ho k D) hm
  exact kept_target (B:=fun e => ((encoding h hw).idx e).val ∉ D) hu hc H hH hcard hd hm he hh
    (fun ht => (sub_inner h hw r k s c).trans (hc₁ ht))
    (fun hp ht => (sub_inner h hw r k s q).trans (hq hp ht))

theorem thin_order (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hn : 3 ≤ (fiber k).card) (hu : ExitShape X r k p q) (hc : RedCandidate X k p q c)
    (ht : ThinBoth (Contraction.inside k) c (if p = q then c else q)) :
    CanPrune canTrim d C w r k := by
  obtain ⟨s,hs,hy,hi,hj⟩ := thin_skip h ht
  refine ⟨s,hs,hy,canTrim_of_order h hw ho hy hn hu hc ∅ (empty_subset _)
    (by simp) (fun _ => hi) ?_⟩
  intro hp _
  rwa [ite_eq_right hp] at hj

end Poly.Layout.Physical.Remote
