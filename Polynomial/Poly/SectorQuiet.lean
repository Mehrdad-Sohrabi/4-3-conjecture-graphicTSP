import Poly.SectorMarks
import Poly.SheetCheckQuiet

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

open Gap.Assembly Poly.Weave.Wide.Patched
variable {h : Recorded d C} {hw : Written d C X w} {U D E : List ℕ} {z : ℝ}
  {Z R : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet} {W : List Sheet}


variable {F : Fin n → ℕ} {A B : Kept h hw D → Fin n} {K : Fin n → Finset (Kept h hw D)}

theorem live_quiet (hz : Outer.Pruned.Spec (encoding h hw) E P l)
    (hsu : ∀ e, ((encoding h hw).idx e).val ∈ D → ((encoding h hw).idx e).val ∈ E)
    (heq : ∀ e, X.a e ∈ fiber k → ((encoding h hw).idx e).val ∈ E → ((encoding h hw).idx e).val ∈ D)
    (hm : Normal X r)
    (ha : Mandate.Oriented G (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
      A B (fiber k) (if decide (k = r) then {v} else ∅) F X.level K (weight l) (liveFlags h hw D l))
    (hc : checkedQuiet (job d C r) w (name d C k) D s = true) :
    Mandate.Win G A B (fiber k) (if decide (k = r) then {v} else ∅)
      F X.level K (weight l) (liveFlags h hw D l) (Hybrid.state l) s := by
  obtain ⟨Z,x,y,i,j,hs,hd,ht⟩ := (checkedQuiet_iff h hw ((down hm.1 hm.2.1) k)).mp hc
  refine win_from_sheet hs.leaf ha ?_ (all_even hz) (live_marks hz hsu ha.flip) ?_
  swap
  · have hi : i ∈ Accounts.crosses X.a X.b (fiber k) Z := by rw [hs.cut];simp
    have hu : X.a i ∈ Z ∨ X.b i ∈ Z := by
      have := (mem_filter.mp hi).2.2.2
      tauto
    exact hz.marginal i fun he => hd _ hu (heq _ (mem_filter.mp hi).2.1 he)

  apply ha.discount
  refine ⟨hs.sub,⟨_,x.property⟩,?_,live_cut hs ha.flip,?_,?_,?_⟩
  · intro e he
    have hf := ha.flip e
    rcases hf with ⟨hu,hv⟩|hf
    · have hx : X.a e.val ∈ Z := by grind
      have := ht _ hx
      grind
    grind
  · intro u hu t
    rw [live_marks hz hsu ha.flip]
    exact X.quiet _ (all_even hz t) u (fun _ => hs.quiet _ hu)
  · intro hr e he
    have hk : k = r := by by_contra hn;simp [hn] at hr
    have hf := ha.flip e
    have ht (he' : X.a e.val ∈ fiber k) : X.b e.val ∈ fiber k := by
      by_contra hn
      have he'' : e.val ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,he',hn⟩
      rw [hk,hm.1] at he''
      exact notMem_empty _ he''
    grind
  split <;> simp

end Poly.Layout.Physical.Remote
