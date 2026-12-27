import Poly.ScopeRows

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
theorem scoped_ordinary (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hl : Leaves d C w r k) (ha : Mandate.Remaining X r k)
    (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hf : Fits f) (hn : name d C k ∉ targets (job d C r) w) (ho : C.Ordinary k) :
    Collect f d X w v l k (invoice X r k) := by
  have hk : k ≠ r := by
    rcases ha with ⟨_,_,hc,_⟩|⟨ht,_⟩|⟨ht,_⟩
    · exact (hc.2.1 (Cover.Installed.closed_circle X ho)).elim
    · exact ht
    exact ht
  have he : EarPay.rate X k ≤ invoice X r k := by
    rw [invoice,adjustment,ite_eq_left (And.intro hk ho),limit,ite_eq_right hk]
    linarith [Nat.cast_nonneg (α:=ℝ) (C.allowance k)]
  rcases hb.2.1 k (mem_filter.mpr ⟨by simp [hk],ho⟩) with
    ⟨hr,hs⟩|⟨W,hW,⟨h₁,hr⟩|⟨h₂,hr⟩⟩
  · rw [hr] at he
    rcases hs with h₁|had|⟨e,b,heq,hp⟩|hh
    · obtain ⟨_,hc⟩ := Mandate.passed_over h hw (down hm.1 hm.2.1) hk hl
      have hh := hc v hv (Cover.Installed.closed_circle X ho)
      have hu : Physical.charge X v k ≤ 2 := by unfold Physical.charge; split <;> omega
      omega
    · exact (hn ((targets_iff h hw (down hm.1 hm.2.1) hm.1).mpr
        ⟨hl,Cover.Installed.closed_circle X ho,Mandate.branch_pivot h hw hm hk hl ho had⟩)).elim
    · obtain ⟨x,y,hp'⟩ := center_pair h hw hm hk hl ho e b heq hp
      let t : Desk := (((graphInput G,d),w),name d C k)
      obtain ⟨m,hm',hc⟩ := ArcHost.s_center_rows (v:=v) h hw hm hk hz hi hp' (hf t).2.1
      exact ⟨m,hm',hc.trans he⟩
    exact include_red h hf (InnerEarns.mono (s_internal_trio h hw hm hk hz hi ho hh) he).red
  · rw [hr] at he
    exact include_red h hf (InnerEarns.mono (s_odd_income_one h hw hm hk hz hi ho W hW h₁) he).red
  rw [hr] at he
  exact include_red h hf (InnerEarns.mono (s_odd_income_two h hw hm hk hz hi ho W hW h₂) he).red

end Poly.Layout.Physical.Remote
