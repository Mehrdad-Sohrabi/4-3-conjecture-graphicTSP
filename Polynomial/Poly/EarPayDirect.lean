import Poly.EarPayInvoice

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Ear.Wiring Poly.Outer.Direct
namespace ArmPay
variable {Q : Fin n → Finset X.Wire}

theorem direct (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hp : rootOf d X w r v k P)
    (hz : Outer.Bundled (encoding h hw) Q (Outer.joint (armScript (job d C r) w).1))
    (hi : Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w →
      ∀ i ∈ fiber k, Q i = X.requestAt k i)
    (hd : ¬ (Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) →
      ∀ i ∈ fiber k, Q i = P i)
    (ht : name d C k ∉ armInward (job d C r) w v.val) :
    ∃ R ⊆ ({v} : Finset (Fin n)),
      Mode d (switches (job d C r) w ++ arms (job d C r) w) X k R (invoice X r k) Q := by
  have ho := down hm.1 hm.2.1
  obtain ⟨hn,he⟩ := not_or.mp (mt (arm_iff h hw hz.bitLaw.valid.den_pos).mpr ht)
  have hc : limit r k ≤ invoice X r k := by
    by_contra! hn'
    obtain ⟨hk,ord,h₁,W,hW⟩ := need_discount hb hn'
    have ha := (arms_iff (r:=r) h hw (ho k)).mpr ⟨Cover.Installed.closed_circle X ord,h₁⟩
    exact he ⟨hk,odd_income_one h hw hm hk hz (hi (.inr ha)) ord W hW h₁⟩
  by_cases ha : name d C k ∈ arms (job d C r) w
  · obtain ⟨hh,h₁⟩ := (arms_iff h hw (ho k)).mp ha
    have hk : k ≠ r := by
      rintro rfl
      simp [hm.1] at h₁
    exact ⟨∅,empty_subset _,Loans.mode_mono (arm_free hk hh h₁ (ho k)
      (List.mem_append.mpr (.inr ha))) hc⟩
  obtain ⟨R,hR,hR'⟩ := hp.resolve_left hn
  exact ⟨R,hR,Loans.mode_mono (mode_append (switch_local hR' (hd (not_or.mpr ⟨hn,ha⟩))) ha) hc⟩

end ArmPay

end Poly.Layout.Physical
