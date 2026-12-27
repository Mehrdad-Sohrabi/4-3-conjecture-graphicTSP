import Poly.QuietRankScore
import Poly.QuietRankMid

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Links Gap.Labelled Gap.Circle.Stem Gap.Slots Poly.Weave
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece}
  {p q c x : ↥(fiber k)} {s : Trio}

set_option maxHeartbeats 700000 in
theorem stage_price (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hy : Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2)
    (hn : 3 ≤ (fiber k).card) (hu : RedDepart X r k p q) (hne : p ≠ q)
    (hc : RedCandidate X k p q c) (hx : RedCandidate X k p q x) {f : Fin n → ℕ}
    (hf : StageOrder (subGraph d C k s) p q c x (fun i => f i.val)) {b : ℕ}
    (ht : ((neigh (subGraph d C k s) c).card = 2 ∧ (neigh (subGraph d C k s) x).card = 2) ∨
      (1 ≤ b ∧ c=x))
    {A B : Kept h hw (localDrop (job d C r) w (name d C k) s) → Fin n}
    (hflip : Flip (fun e => X.a e.val) (fun e => X.b e.val) A B (fiber k))
    (hd : ∀ e, A e ∈ fiber k → B e ∈ fiber k → f (B e) < f (A e)) :
    (∀ i ∈ fiber k, exits A i ≠ ∅) ∧
    ∀ P : Fin n → Finset (Kept h hw (localDrop (job d C r) w (name d C k) s)),
      (∀ v ∈ fiber k, Mandate.Best (fun e => X.a e.val) (fun e => X.b e.val) v (exits A v) (P v)) →
      Mandate.bill (fiber k) A P ≤ 2 * (fiber k).card + (C.allowance k + b) := by
  let D := localDrop (job d C r) w (name d C k) s
  have hdel (e : X.Wire) (he : ¬ ((encoding h hw).idx e).val ∉ D) :
      X.a e ∈ fiber k ∧ X.b e ∈ fiber k := by
    obtain ⟨ha,hb⟩ := localDrop_inside h hw (not_not.mp he)
    exact ⟨mem_fiber.mpr ha,mem_fiber.mpr hb⟩
  have hmin := (sub_strong h k s).mp hy {q} q (mem_univ _) (mem_singleton_self _) p
    (mem_univ _) (mt mem_singleton.mp hne)
  rw [Shore.singleton] at hmin
  exact stage_score (R:=fun e => ((encoding h hw).idx e).val ∉ D)
    hu hne hc hx hf ht hdel (sub_member h hw r k s hy hn) (sub_exit h hw r k s hy hn)
      (same_ports h hw r k s) (sub_inner h hw r k s) hmin hflip hd
      (stage_orient hflip hd) (stage_mid hf hflip hd)

end Poly.Layout.Physical.Remote
