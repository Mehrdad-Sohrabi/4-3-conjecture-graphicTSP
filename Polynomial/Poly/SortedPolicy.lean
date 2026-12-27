import Poly.SortedBill

/-! # Applying ordered or switched rules to all untagged members -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

def LocalPlan (h : Recorded d C) (hw : Written d C X w) (r : C.Piece) (P : Fin n → Finset X.Wire) :=
  (∀ k, name d C k ∈ declined (job d C r) w → GateAt X P k) ∧
  ∀ k, name d C k ∉ declined (job d C r) w → Records h hw r k P

theorem local_plan (h : Recorded d C) (hw : Written d C X w) (r : C.Piece) :
    ∃ P, Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P ∧ LocalPlan h hw r P :=
  Physical.allocated h hw r _

def PlainPrices (X : Wiring C.packing G) (r : C.Piece) :=
  ∀ k, Contraction.Plain k → Mandate.Price X k (decide (k = r)) (limit r k)

theorem LocalPlan.safe {h : Recorded d C} {hw : Written d C X w} (hp : LocalPlan h hw r P)
    (ho : Downward X) (ht : PlainPrices X r) : Bundle P X.a X.b := by
  intro v hv
  let k := C.owner v
  have hk : v ∈ fiber k := mem_fiber.mpr rfl
  by_cases hf : name d C k ∈ declined (job d C r) w
  · exact (hp.1 k hf).safe v hk hv
  exact ((early h hw ho hf (ht k) (hp.2 k hf)).1 v hk hv).2

def Leaves (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) :=
  name d C k ∈ terminals (job d C r) w

theorem LocalPlan.rules {h : Recorded d C} {hw : Written d C X w} (hp : LocalPlan h hw r P)
    (ho : Downward X) (he : ∀ k, k ≠ r → X.Outlet k) (ht : PlainPrices X r) (hk : ¬ Leaves d C w r k) :
    ∃ v ∈ fiber k, Mode d (switches (job d C r) w) X k (if k = r then {v} else ∅) (limit r k) P := by
  by_cases hs : name d C k ∈ switches (job d C r) w
  · obtain ⟨hc,hf,hb⟩ := (switch_iff h hw (ho k)).mp hs
    obtain ⟨v,hv⟩ := Contraction.onto C.packing k
    have hm := mem_fiber.mpr hv
    refine ⟨v,hm,?_⟩
    rw [Mode,ite_eq_left hs]
    exact low_fee hm (ho k) hc (he k) (hp.1 k hf) hb
  have hf : name d C k ∉ declined (job d C r) w := by
    intro hf
    exact hk (List.mem_filter.mpr ⟨hf,by simp [hs]⟩)
  obtain ⟨_,v,hv,hr⟩ := early h hw ho hf (ht k) (hp.2 k hf)
  refine ⟨v,hv,?_⟩
  simp only [Mode,ite_eq_right hs]
  simp only [decide_eq_true_eq] at hr
  intro I hi p B
  exact hr p B

end Poly.Layout.Physical
