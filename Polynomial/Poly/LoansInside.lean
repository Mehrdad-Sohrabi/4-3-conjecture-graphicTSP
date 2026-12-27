import Poly.LoansInward

/-! # Cost transfers under the alternative, internal requests -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire} {v : Fin n}

namespace Loans

def Internal (d : Record) (X : Wiring C.packing G) (r : C.Piece) (w : Solution)
    (v : Fin n) (k : C.Piece) (b : ℝ) :=
  let l := Outer.joint (alternate (job d C r) w).1
  Earns G (fiber k) v X.level (fun i =>
    Hybrid.shared ((graphInput G,d),v.val) w (Hybrid.state l i)) (weight l)
    (Weave.station (graphInput G,d) w (name d C k)) b

theorem Internal.mono {a b : ℝ} (h : Internal d X r w v k a) (he : a ≤ b) :
    Internal d X r w v k b := by
  obtain ⟨q,hq,hc⟩ := h
  exact ⟨q,hq,hc.trans he⟩

def InteriorCosts (d : Record) (X : Wiring C.packing G) (w : Solution) (r : C.Piece) (v : Fin n) :=
  (∀ k, Leaves d C w r k → Internal d X r w v k (invoice X r k)) ∧
  (∀ k, Borrow d X w r k → Internal d X r w v k (base k - 1))

theorem inner_iff (h : Recorded d C) (hw : Written d C X w)
    (hd : 0 < (Outer.joint (alternate (job d C r) w).1).den) :
    name d C k ∈ inward (job d C r) w v.val ↔
      Leaves d C w r k ∨ k ≠ r ∧ Internal d X r w v k (base k - 1) := by
  rw [inward,List.mem_append,choices,List.mem_filter]
  simp only [job,name_mem h k,true_and,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,beq_iff_eq,(name_inj h).eq_iff]
  exact or_congr Iff.rfl (and_congr_right fun _ => exact_test h hw hd)

theorem inner_paid (hx : InteriorCosts d X w r v)
    (ht : Leaves d C w r k ∨ k ≠ r ∧ Internal d X r w v k (base k - 1)) :
    Internal d X r w v k (invoice X r k) := by
  rcases ht with ht|⟨he,hh⟩
  · exact hx.1 k ht
  exact hh.mono (invoice_floor he)

theorem inner_direct (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (hp : LocalPlan h hw r P)
    (hv : rootOf d X w r v k P)
    (hx : InteriorCosts d X w r v)
    (ht : ¬(Leaves d C w r k ∨ k ≠ r ∧ Internal d X r w v k (base k - 1))) :
    ∃ R ⊆ ({v} : Finset (Fin n)), Mode d (switches (job d C r) w) X k R (invoice X r k) P := by
  obtain ⟨hl,hs⟩ := not_or.mp ht
  obtain ⟨R,hR,hr⟩ := hv.resolve_left hl
  by_cases hc : 0 ≤ adjustment X r k
  · exact ⟨R,hR,mode_mono hr (le_add_of_nonneg_right hc)⟩
  have hneg := lt_of_not_ge hc
  unfold adjustment at hneg
  split at hneg
  · rename_i he
    obtain ⟨hne,hk⟩ := he
    obtain ⟨_,hm⟩ := low (sub_neg.mp hneg)
    by_cases hm' : Mandate.Price X k false (base k - 1)
    · exact ⟨∅,empty_subset _,mode_mono (discount h hw ho hp hne hk hm') (invoice_floor hne)⟩
    exact (hs ⟨hne,hx.2 k ⟨hl,hne,hk,hm',hm.resolve_left hm'⟩⟩).elim
  exact (lt_irrefl _ hneg).elim

end Loans
def InnerLoansPaid (C : Cover G) (d : Record) : Prop :=
  ∃ r : C.Piece,
  let j := job d C r
  let w := layout j
  let l := Outer.joint (alternate j w).1
  ∀ (h : Recorded d C) (X : Wiring C.packing G) (hw : Written d C X w), Normal X r →
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ →
    (∀ k, Leaves d C w r k → Mandate.Remaining X r k) →
    ∀ v : Fin n, C.owner v = r → ∀ Q : Fin n → Finset X.Wire, Outer.Bundled (encoding h hw) Q l →
      (∀ k, Leaves d C w r k → ∀ i ∈ fiber k, Q i = X.requestAt k i) →
      Loans.InteriorCosts d X w r v

theorem innerLoans_bound (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hs : InnerLoansPaid C d) : Bounds C (innerLoans (graphInput G,d)) := by
  obtain ⟨r,hs⟩ := hs
  obtain ⟨X,hw,hr,he,ha,hl,hb,hp,hx⟩ := Mandate.outcome h hg hn r
  let j := job d C r
  let w := layout j
  have ho := down hr he
  have hm : Normal X r := ⟨hr,he,ha,hl,fun k hk => hb.1 k (by simp [hk])⟩
  obtain ⟨P,hq,ht⟩ := local_plan h hw r
  obtain ⟨v,hv,hv'⟩ := anchored hg hm h hw ht
  have heq : @Finset.univ C.Piece SetLike.instFintype = (univ : Finset C.Piece) := by ext; simp
  simp only [Finset.compl_eq_univ_sdiff,heq] at hb hs
  obtain ⟨Q,hq',hb',hi,hd⟩ := reassigned h hw hq (ht.safe ho hp)
  have hz := valid_plan h hw _ hq' hb'
  have hc := hs h X hw hm hb hx v hv Q hz hi
  apply inner_tried h v hv (w:=w) rfl
  refine Hybrid.bounds h hw ho v (alternate j w).1.2 (switches j w) (Loans.inward j w v.val) hz
    (Loans.invoice X r) ?_ ?_
  · intro l k
    have hu := Loans.inner_iff (r:=r) (k:=k) (v:=v) h hw hz.bitLaw.valid.den_pos
    split
    · rename_i hh
      exact Loans.inner_paid hc (hu.mp hh)
    rename_i hh
    have hu' := mt hu.mpr hh
    obtain ⟨R,hR,hr'⟩ := Loans.inner_direct h hw ho ht (hv' k) hc hu'
    exact ⟨R,hR,switch_local hr' (hd k (not_or.mp hu').1)⟩
  rw [heq]
  exact Loans.pool hb

end Poly.Layout.Physical
