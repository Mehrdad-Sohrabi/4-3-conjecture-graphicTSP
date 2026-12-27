import Poly.AllController
import Poly.AllPrepared
import Poly.AllSelect
import Poly.PatchedBounds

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
set_option maxHeartbeats 550000 in
theorem trim_settle (prepare : Preparation) (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hyb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hx : ∀ k, Leaves d C w r k → Mandate.Remaining X r k)
    (hg : TwoConnected G) (ht : LocalPlan h hw r P)
    (hq : Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P)
    (hp : Bundle P X.a X.b)
    (he : w = layout (job d C r)) :
    Bounds C (trimTests redCoreStation (graphInput G,d)) := by
  have ho := down hm.1 hm.2.1
  obtain ⟨T,hq',hb',hi,hd,hr⟩ := redDual_reassigned h hw hq hp
  obtain ⟨Q,hap,v,hv,hv'⟩ := prepare h hw hm hx hg ht hq' hb'
  have hf := redCoreFits
  let j := job d C r
  apply trim_tried h v hv he
  refine Wide.Patched.s_bounds (panel redCoreStation) catalog h hw ho v (flipList j w) _ (Wide.common_of_pruned hap.spec) (invoice X r) ?_ ?_ (fun _ => rfl)
  · intro k
    by_cases hsel : Selected d C w r k
    · unfold Wide.Patched.Price
      rw [ite_eq_right (fun h => (trimPick_iff.mp h).2 hsel)]
      rw [hv,catalog_eq,ite_eq_left hsel]
      exact (hv' k).2 hsel
    have hz := pruned_scoped hap.spec (drop_inside h hw r) (k:=k)
      (fun _ he hh => hsel (hh ▸ (All.prune_drop h hw he).2))
    have hsame := fun i => hap.same i
    have hu := pick_iff (r:=r) (k:=k) (v:=v) h hw hz.valid.den_pos
    have hil (hn : name d C k ∉ targets j w) (hh : Leaves d C w r k ∨ name d C k ∈ arms j w)
        (hc : C.circlePart k) (i) (hi' : i ∈ fiber k) : Q i = X.requestAt k i :=
      (hsame k hsel hn i hi').trans (hi k hh hc i hi')
    unfold Wide.Patched.Price
    split
    · rename_i hh
      obtain ⟨hl|⟨hk,ht⟩,hn⟩ := hu.mp (trimPick_iff.mp hh).1
      · by_cases hc : C.Ordinary k
        · exact scoped_ordinary h hw hm hv hz (hil hn (.inl hl) (Cover.Installed.closed_circle X hc))
            hl (hx k hl) hyb hf hn hc
        have hsmall : (activeVertices X k).card ≤ 2 := by
          by_contra! hh
          exact hsel ((pruneEligible_iff h hw).mpr ⟨hl,noncircle (hx k hl) hc,hh⟩)
        have hh := s_collect_dual_small h hw hm hv hz (hx k hl) hc
          (local_ring (hr k hl (noncircle (hx k hl) hc)) (hsame k hsel hn)) hsmall
        simp only [invoice,adjustment,hc,and_false,ite_false,add_zero]
        exact hh
      exact include_red h hf (InnerEarns.mono ht (invoice_floor hk)).red
    rename_i hh
    suffices hh' : ∃ R ⊆ ({v} : Finset (Fin n)),
        Mode d (flipList j w) X k R (invoice X r k) Q by
      obtain ⟨R,hR,hu⟩ := hh'
      rw [hv,catalog_eq,ite_eq_right hsel]
      exact Wide.Patched.of_nil (scope_direct hz hR hu)
    refine Remote.s_direct h hw hm hyb (hv' k).1 hz ?_ ?_ (hap.pivot k)
      (fun ht => hh (trimPick_iff.mpr ⟨ht,hsel⟩))
    · intro ha
      have ⟨hc,h₁⟩ := (arms_iff h hw (ho k)).mp ha
      refine hil ?_ (.inr ha) hc
      intro hs'
      obtain ⟨_,_,⟨a⟩⟩ := (targets_iff h hw ho hm.1).mp hs'
      rw [a.size] at h₁
      omega
    intro hn i hi'
    have hnot : name d C k ∉ targets j w := fun ht =>
      hn (.inl ((targets_iff h hw ho hm.1).mp ht).1)
    exact (hsame k hsel hnot i hi').trans (hd k hn i hi')
  have heq : @Finset.univ C.Piece SetLike.instFintype = (univ : Finset C.Piece) := by ext; simp
  rw [heq]
  exact ArmPay.pool hyb


end Poly.Layout.Physical.Remote.All
