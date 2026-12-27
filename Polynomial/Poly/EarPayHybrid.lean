import Poly.EarPayDirect
import Poly.EarPayOutput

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

def Paid (C : Cover G) (d : Record) :=
  ∃ r : C.Piece,
  let j := job d C r
  let w := layout j
  let l := Outer.joint (armScript j w).1
  ∀ (h : Recorded d C) (X : Wiring C.packing G) (hw : Written d C X w), Normal X r →
    EarPay.Balanced X ({r} : Finset C.Piece)ᶜ →
    ∀ v : Fin n, C.owner v = r → ∀ Q : Fin n → Finset X.Wire, Outer.Bundled (encoding h hw) Q l →
      ∀ k, Leaves d C w r k → Mandate.Remaining X r k →
        (∀ i ∈ fiber k, Q i = X.requestAt k i) → InnerEarns d X w v l k (invoice X r k)

theorem trials_bound (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hs : Paid C d) : Bounds C (armTrials (graphInput G,d)) := by
  obtain ⟨r,hs⟩ := hs
  obtain ⟨X,hw,hr,he,ha,hl,hb,hp,hx⟩ := Mandate.outcome h hg hn r
  obtain ⟨Y,hy,_,_,_,_,hyb⟩ := layout_arm_allocation h hg hn r
  have heqXY := written_unique hw hy
  subst Y
  let j := job d C r
  let w := layout j
  have ho := down hr he
  have hm : Normal X r := ⟨hr,he,ha,hl,fun k hk => hb.1 k (by simp [hk])⟩
  obtain ⟨P,hq,ht⟩ := local_plan h hw r
  obtain ⟨v,hv,hv'⟩ := anchored hg hm h hw ht
  have heq : @Finset.univ C.Piece SetLike.instFintype = (univ : Finset C.Piece) := by ext; simp
  simp only [Finset.compl_eq_univ_sdiff,heq] at hyb hs
  obtain ⟨Q,hq',hb',hi,hd⟩ := arm_reassigned h hw hq (ht.safe ho hp)
  have hz := valid_plan h hw _ hq' hb'
  have hc := hs h X hw hm hyb v hv Q hz
  apply arm_tried h v hv (w:=w) rfl
  refine Hybrid.bounds h hw ho v (armScript j w).1.2 (switches j w ++ arms j w)
    (armInward j w v.val) hz (invoice X r) ?_ ?_
  · intro l k
    have hu := arm_iff (r:=r) (k:=k) (v:=v) h hw hz.bitLaw.valid.den_pos
    split
    · rename_i hh
      rcases hu.mp hh with hk|⟨hk,ht'⟩
      · exact hc k hk (hx k hk) (hi k (.inl hk))
      exact InnerEarns.mono ht' (invoice_floor hk)
    rename_i hh
    exact direct h hw hm hyb (hv' k) hz (hi k) (hd k) hh
  rw [heq]
  exact pool hyb

end ArmPay

end Poly.Layout.Physical
