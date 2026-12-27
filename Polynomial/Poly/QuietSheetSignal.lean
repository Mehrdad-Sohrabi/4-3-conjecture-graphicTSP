import Poly.RedRunOptions
import Poly.RedManyMenu

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {Z : Finset (Fin n)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Gap.Labelled
variable {x y : ↥Z} {i j : X.Wire}

theorem inner_at (hz : Z ⊆ fiber k) (hc : Accounts.crosses X.a X.b (fiber k) Z = {i,j})
    (hx : OuterSite X.a X.b Z i x.val) (hy : OuterSite X.a X.b Z j y.val)
    (hne : x ≠ y) :
    Missing.inner X.a X.b (fiber k) x.val = insert i (Missing.inner X.a X.b Z x.val) := by
  have hi : i ∈ Accounts.crosses X.a X.b (fiber k) Z := by rw [hc];simp
  have ha := (mem_filter.mp hi).2
  have hv := x.property
  have hne' := Subtype.val_injective.ne hne
  ext f
  have hu := @hz (X.a f)
  have hw := @hz (X.b f)
  have h : X.a f ∈ fiber k ∧ X.b f ∈ fiber k ∧ (X.a f ∈ Z ↔ X.b f ∉ Z) → f = i ∨ f = j := by
    intro hf
    have hm : f ∈ Accounts.crosses X.a X.b (fiber k) Z := mem_filter.mpr ⟨mem_univ _,hf⟩
    simpa [hc] using hm
  simp only [Missing.inner,Labelled.inc,mem_insert,mem_filter,mem_univ,true_and]
  unfold OuterSite at hx hy
  grind

theorem inner_away (hz : Z ⊆ fiber k) (hc : Accounts.crosses X.a X.b (fiber k) Z = {i,j})
    (hx : OuterSite X.a X.b Z i x.val) (hy : OuterSite X.a X.b Z j y.val)
    (v : Fin n) (hv : v ∈ Z) (hvx : v ≠ x.val) (hvy : v ≠ y.val) :
    Missing.inner X.a X.b Z v = Missing.inner X.a X.b (fiber k) v := by
  ext f
  have hu := @hz (X.a f)
  have hw := @hz (X.b f)
  have h : X.a f ∈ fiber k ∧ X.b f ∈ fiber k ∧ (X.a f ∈ Z ↔ X.b f ∉ Z) → f = i ∨ f = j := by
    intro hf
    have hm : f ∈ Accounts.crosses X.a X.b (fiber k) Z := mem_filter.mpr ⟨mem_univ _,hf⟩
    simpa [hc] using hm
  simp only [Missing.inner,Labelled.inc,mem_filter,mem_univ,true_and]
  unfold OuterSite at hx hy
  grind

theorem inner_odd (hz : Z ⊆ fiber k) (hc : Accounts.crosses X.a X.b (fiber k) Z = {i,j})
    (hx : OuterSite X.a X.b Z i x.val) (hy : OuterSite X.a X.b Z j y.val)
    (hne : x ≠ y) (hq : ∀ v ∈ Z, ¬ X.Active k v)
    (B : X.Wire → Bool) (hb : ∀ v, Even ((Labelled.inc X.a X.b v).filter fun e => B e).card) :
    Odd (Accounts.marks X.a X.b Z B x.val) ↔ B i = true := by
  have he := X.quiet (k:=k) B hb x.val (fun _ => hq _ x.property)
  have hn : i ∉ Missing.inner X.a X.b Z x.val := by
    intro hi
    have hh := (mem_filter.mp hi).2
    unfold OuterSite at hx
    grind
  unfold Accounts.marks at he ⊢
  rw [inner_at hz hc hx hy hne,filter_insert] at he
  have hn' : i ∉ (Missing.inner X.a X.b Z x.val).filter (fun e => B e) :=
    fun h => hn (mem_filter.mp h).1
  cases hi : B i <;> simp [hi,hn',Nat.even_add,Nat.not_even_iff_odd] at he ⊢
  · exact he
  exact he

theorem inner_signal (hz : Z ⊆ fiber k) (hc : Accounts.crosses X.a X.b (fiber k) Z = {i,j})
    (hx : OuterSite X.a X.b Z i x.val) (hy : OuterSite X.a X.b Z j y.val)
    (hne : x ≠ y) (hq : ∀ v ∈ Z, ¬ X.Active k v)
    (B : X.Wire → Bool) (hb : ∀ v, Even ((Labelled.inc X.a X.b v).filter fun e => B e).card) :
    B i = B j ∧ ∀ v, Odd (Accounts.marks X.a X.b Z B v) ↔ B i = true ∧ (v = x.val ∨ v = y.val) := by
  have hm := parity_two (S:=Z) (fun e => (X.physical e).ne) hb (Subtype.val_injective.ne hne)
    (by
      intro v hv hvx hvy
      rw [inner_away hz hc hx hy v hv hvx hvy]
      exact hq v hv)
  have hs : flag (Missing.inner X.a X.b Z x.val) B = true ↔ B i = true := by
    rw [flag,decide_eq_true_eq]
    exact inner_odd hz hc hx hy hne hq B hb
  simp only [hs] at hm
  refine ⟨?_,hm⟩
  have h := (inner_odd hz (hc.trans (pair_comm i j)) hy hx hne.symm hq B hb).symm.trans (hm y.val)
  cases h₁ : B i <;> cases h₂ : B j <;> simp [h₁,h₂] at h ⊢

end Poly.Layout.Physical.Remote
