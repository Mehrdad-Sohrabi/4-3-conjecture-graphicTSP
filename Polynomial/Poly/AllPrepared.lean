import Poly.AllApprove
import Poly.AllCompute
import Poly.PatchedCore
import Poly.TrimAnchor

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

def Prepared (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (Y P : Fin n → Finset X.Wire) (l : Coupling.Law (List Bool)) : Prop :=
  ∃ Q, Approved h hw r P Q l ∧ ∃ v : Fin n, C.owner v = r ∧
    ∀ k, rootOf d X w r v k Y ∧
      (Selected d C w r k → Wide.Patched.DirectPrice (patches (job d C r) w (name d C k))
        X v d (flipList (job d C r) w) k (weight l) (Hybrid.state l) ((encoding h hw).row l)
          (invoice X r k))

def Preparation : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {Y P : Fin n → Finset X.Wire} {T : Rows}
    (h : Recorded d C) (hw : Written d C X w), Normal X r →
    (∀ k, Leaves d C w r k → Mandate.Remaining X r k) → TwoConnected G →
    LocalPlan h hw r Y → Outer.Requests (encoding h hw) T P → Bundle P X.a X.b →
    Prepared h hw r Y P (prunedLaw (job d C r) w (targets (job d C r) w)
      (allDrops d C w r) (merged (job d C r) w T))

variable {h : Recorded d C} {hw : Written d C X w} {Y : Fin n → Finset X.Wire}

theorem Prepared.of_each (hg : TwoConnected G) (hm : Normal X r) (ht : LocalPlan h hw r Y)
    (hz : Approved h hw r P Q l)
    (price : ∀ k, Selected d C w r k → ∃ u ∈ fiber k, ∀ v : Fin n, (k = r → v = u) →
      Wide.Patched.DirectPrice (patches (job d C r) w (name d C k)) X v d
        (flipList (job d C r) w) k (weight l) (Hybrid.state l) ((encoding h hw).row l)
        (invoice X r k)) : Prepared h hw r Y P l := by
  have ho := down hm.1 hm.2.1
  have exists_root : ∃ v : Fin n, C.owner v = r ∧ rootOf d X w r v r Y ∧
      (Selected d C w r r →
        Wide.Patched.DirectPrice (patches (job d C r) w (name d C r)) X v d
          (flipList (job d C r) w) r (weight l) (Hybrid.state l) ((encoding h hw).row l)
          (invoice X r r)) := by
    by_cases hr : Selected d C w r r
    · obtain ⟨v,hv,ha⟩ := price r hr
      exact ⟨v,mem_fiber.mp hv,.inl ((pruneEligible_iff h hw).mp hr).1,fun _ => ha v (fun _ => rfl)⟩
    by_cases hl : Leaves d C w r r
    · obtain ⟨v,hv⟩ := Contraction.onto C.packing r
      exact ⟨v,hv,.inl hl,fun hh => (hr hh).elim⟩
    obtain ⟨u,hu,hu'⟩ := ht.rules ho hm.2.1 (hm.plain_prices hg) hl
    exact ⟨u,mem_fiber.mp hu,.inr ⟨_,by simp,hu'⟩,fun hh => (hr hh).elim⟩
  obtain ⟨v,hv,hr,hprice⟩ := exists_root
  refine ⟨Q,hz,v,hv,?_⟩
  intro k
  by_cases hk : k = r
  · subst k
    exact ⟨hr,hprice⟩
  constructor
  · by_cases hl : Leaves d C w r k
    · exact .inl hl
    obtain ⟨u,_,hu⟩ := ht.rules ho hm.2.1 (hm.plain_prices hg) hl
    rw [ite_eq_right hk] at hu
    exact .inr ⟨∅,empty_subset _,hu⟩
  intro hs
  obtain ⟨_,_,hp⟩ := price k hs
  exact hp v (fun hh => (hk hh).elim)

end Poly.Layout.Physical.Remote.All
