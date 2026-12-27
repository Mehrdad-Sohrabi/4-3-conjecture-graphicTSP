import Poly.TrimApprove
import Poly.ScopeWide
import Poly.ScopeOrdinary
import Poly.ScopeRing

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

variable {h : Recorded d C} {hw : Written d C X w} {Y : Fin n → Finset X.Wire}

def Spent (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) (v : Fin n)
    (Q : Fin n → Finset X.Wire) :=
  let D := pickList d C w r k
  Rule G (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
      (fiber k) (if k = r then {v} else ∅) X.level (limit r k)
      (Outer.Pruned.restrict (encoding h hw) D Q)

theorem anchoring (hg : TwoConnected G) (hm : Normal X r) (hp : LocalPlan h hw r P)
    (hz : Approved h hw r Y Q l) :
    ∃ v : Fin n, C.owner v = r ∧ ∀ k, rootOf d X w r v k P ∧
      (Selected d C w r k → Spent h hw r k v Q) := by
  have ho := down hm.1 hm.2.1
  have each (k) : ∃ v : Fin n, v ∈ fiber k ∧ rootOf d X w r v k P ∧
      (Selected d C w r k → Spent h hw r k v Q) := by
    by_cases hk : Selected d C w r k
    · obtain ⟨v,hv,ht⟩ := (selected_certificate ho hk (hz.ticket _ hk)).2
      simp only [decide_eq_true_eq] at ht
      exact ⟨v,hv,.inl ((pruneNames_iff h hw).mp hk).1,fun _ => ht⟩
    obtain ⟨v,hv⟩ := Contraction.onto C.packing k
    by_cases hl : Leaves d C w r k
    · exact ⟨v,mem_fiber.mpr hv,.inl hl,fun a => (hk a).elim⟩
    obtain ⟨u,hu,hr⟩ := hp.rules ho hm.2.1 (hm.plain_prices hg) hl
    exact ⟨u,hu,.inr ⟨(if k = r then {u} else ∅),by split <;> simp,hr⟩,fun a => (hk a).elim⟩
  obtain ⟨v,hv,ht,hz'⟩ := each r
  refine ⟨v,mem_fiber.mp hv,?_⟩
  intro k
  by_cases hk : k = r
  · subst k
    exact ⟨ht,hz'⟩
  constructor
  · by_cases hl : Leaves d C w r k
    · exact .inl hl
    obtain ⟨u,hu,hr⟩ := hp.rules ho hm.2.1 (hm.plain_prices hg) hl
    rw [ite_eq_right hk] at hr
    exact .inr ⟨∅,empty_subset _,hr⟩
  intro hn
  obtain ⟨u,_,hu⟩ := (selected_certificate ho hn (hz.ticket _ hn)).2
  simp only [decide_eq_true_eq,ite_eq_right hk] at hu
  unfold Spent
  simp only [ite_eq_right hk]
  exact hu

theorem approved_direct (hm : Normal X r) (hz : Approved h hw r Y Q l)
    (hk : Selected d C w r k) (ht : Spent h hw r k v Q) :
    Hybrid.DirectPrice X v d (flipList (job d C r) w) k (weight l) ((encoding h hw).row l)
      (invoice X r k) := by
  have ho := down hm.1 hm.2.1
  have hc := ((pruneNames_iff h hw).mp hk).2.1
  have hn : ¬C.Ordinary k := fun ha => hc (Cover.Installed.closed_circle X ha)
  have hu : name d C k ∉ flipList (job d C r) w := by
    simp only [flipList,List.mem_append]
    rintro ((h₁|h₁)|h₁)
    · exact hc ((switch_iff h hw (ho k)).mp h₁).1
    · exact hc ((arms_iff h hw (ho k)).mp h₁).1
    exact not_pivot h hw hm hk h₁
  simp only [invoice,adjustment,hn,and_false,ite_false,add_zero]
  exact live_direct hz.spec (from_list h hw hk) (fun e ha => from_all h hw hk e (.inl ha))
    (fun i e he hx => hz.avoids i e he (from_list h hw hk e hx)) hu
    (R:= if k = r then {v} else ∅) (by split <;> simp) ht

end Poly.Layout.Physical.Remote
