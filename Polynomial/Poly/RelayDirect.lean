import Poly.RelayReady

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

theorem pick_iff (h : Recorded d C) (hw : Written d C X w) (hd : 0 < l.den) :
    name d C k ∈ pick (job d C r) w v.val l ↔
    (Leaves d C w r k ∨ k ≠ r ∧ InnerEarns d X w v l k (base k - 1)) ∧
      name d C k ∉ targets (job d C r) w := by
  rw [pick,List.mem_filter,List.mem_append,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,Loans.choices,List.mem_filter]
  refine and_congr_left fun _ => ?_
  simp only [job,name_mem h k,true_and,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,beq_iff_eq,(name_inj h).eq_iff]
  exact or_congr Iff.rfl (and_congr_right fun _ => Loans.exact_test h hw hd)

theorem direct (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hp : rootOf d X w r v k P)
    (hz : Outer.Bundled (encoding h hw) Q l)
    (hi : name d C k ∈ arms (job d C r) w → ∀ i ∈ fiber k, Q i = X.requestAt k i)
    (hd : ¬ (Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) →
      ∀ i ∈ fiber k, Q i = P i)
    (hs : name d C k ∈ targets (job d C r) w → ∃ i ∈ fiber k, Q i = X.outs k)
    (ht : name d C k ∉ pick (job d C r) w v.val l) :
    ∃ R ⊆ ({v} : Finset (Fin n)),
      Mode d (flipList (job d C r) w) X k R (invoice X r k) Q := by
  have ho := down hm.1 hm.2.1
  by_cases hu : name d C k ∈ targets (job d C r) w
  · exact ⟨∅,empty_subset _,pivot_mode h hw hm hb hu (hs hu)⟩
  obtain ⟨hn,he⟩ := not_or.mp (fun hh => ht ((pick_iff h hw hz.bitLaw.valid.den_pos).mpr ⟨hh,hu⟩))
  have hc : limit r k ≤ invoice X r k := by
    by_contra! hn'
    obtain ⟨hk,ord,h₁,W,hW⟩ := need_discount hb hn'
    have ha := (arms_iff (r:=r) h hw (ho k)).mpr ⟨Cover.Installed.closed_circle X ord,h₁⟩
    exact he ⟨hk,odd_income_one h hw hm hk hz (hi ha) ord W hW h₁⟩
  by_cases ha : name d C k ∈ arms (job d C r) w
  · obtain ⟨hh,h₁⟩ := (arms_iff h hw (ho k)).mp ha
    have hk : k ≠ r := by
      rintro rfl
      simp [hm.1] at h₁
    exact ⟨∅,empty_subset _,mode_append (Loans.mode_mono (arm_free hk hh h₁ (ho k)
      (List.mem_append.mpr (.inr ha))) hc) hu⟩
  obtain ⟨R,hR,hR'⟩ := hp.resolve_left hn
  exact ⟨R,hR,mode_append
    (Loans.mode_mono (mode_append (switch_local hR' (hd (not_or.mpr ⟨hn,ha⟩))) ha) hc) hu⟩

end Poly.Layout.Physical.Remote
