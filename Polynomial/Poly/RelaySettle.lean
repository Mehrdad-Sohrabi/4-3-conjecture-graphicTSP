import Poly.RelayStandard
import Poly.RelayInstall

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

def RingBudget (f : Desk → Station) (C : Cover G) (d : Record) (r : C.Piece) :=
  ∀ (h : Recorded d C) (X : Wiring C.packing G) (w : Solution)
    (hw : Written d C X w), Normal X r → ∀ v : Fin n, C.owner v = r →
    ∀ Q : Fin n → Finset X.Wire, ∀ l : Coupling.Law (List Bool), Outer.Bundled (encoding h hw) Q l →
      ∀ k, Leaves d C w r k → Mandate.Remaining X r k → ¬ C.Ordinary k →
        RingDual X k Q → Collect f d X w v l k (limit r k)

theorem tried (h : Recorded d C) (v : Fin n) (hv : C.owner v = r) (he : w = layout (job d C r))
    (hb : Bounds C (Wide.run (panel f) ((graphInput G,d),v.val) w
      (distributeLaw (job d C r) w (g (job d C r,w))) (flipList (job d C r) w)
      (pick (job d C r) w v.val (distributeLaw (job d C r) w (g (job d C r,w)))))) :
    Bounds C (tests f g (graphInput G,d)) := by
  have hq : named ((graphInput G,d),v.val) = job d C r := by rw [named,job,←hv,name_owner h]
  subst w
  refine more hb ?_
  intro x hx
  refine List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr (by rw [order_eq h]; exact v.isLt),?_⟩
  simp only [pass,task,hq]
  exact hx

theorem settle (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hyb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hx : ∀ k, Leaves d C w r k → Mandate.Remaining X r k)
    (hv : C.owner v = r) (hv' : ∀ k, rootOf d X w r v k P)
    (hq : Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P)
    (hp : Bundle P X.a X.b)
    (hf : Fits f) (hs : RingBudget f C d r) (he : w = layout (job d C r)) :
    Bounds C (tests f redRows (graphInput G,d)) := by
  have ho := down hm.1 hm.2.1
  obtain ⟨T,hq',hb',hi,hd,hr⟩ := redDual_reassigned h hw hq hp
  obtain ⟨Q,hz,hsame,hnew⟩ := ready (r:=r) h hw hm hq' hb'
  let j := job d C r
  apply tried h v hv he
  refine Wide.bounds (panel f) h hw ho v (flipList j w) _ hz (invoice X r) ?_ ?_ (fun _ => rfl)
  · intro k
    have hu := pick_iff (r:=r) (k:=k) (v:=v) h hw hz.bitLaw.valid.den_pos
    have hil (hn : name d C k ∉ targets j w) (hh : Leaves d C w r k ∨ name d C k ∈ arms j w)
        (hc : C.circlePart k) (i) (hi' : i ∈ fiber k) : Q i = X.requestAt k i :=
      (hsame k hn i hi').trans (hi k hh hc i hi')
    split
    · rename_i hh
      obtain ⟨hl|⟨hk,ht⟩,hn⟩ := hu.mp hh
      · by_cases hc : C.Ordinary k
        · exact usual h hw hm hv hz (hil hn (.inl hl) (Cover.Installed.closed_circle X hc))
            hl (hx k hl) hyb hf hn hc
        have hh := hs h X w hw hm v hv Q _ hz k hl (hx k hl) hc
          (local_ring (hr k hl (noncircle (hx k hl) hc)) (hsame k hn))
        simp only [invoice,adjustment,hc,and_false,ite_false,add_zero]
        exact hh
      exact include_red h hf (InnerEarns.mono ht (invoice_floor hk)).red
    rename_i hh
    refine Remote.direct h hw hm hyb (hv' k) hz ?_ ?_ (hnew k) hh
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
    exact (hsame k hnot i hi').trans (hd k hn i hi')
  have heq : @Finset.univ C.Piece SetLike.instFintype = (univ : Finset C.Piece) := by ext; simp
  rw [heq]
  exact ArmPay.pool hyb

end Poly.Layout.Physical.Remote
