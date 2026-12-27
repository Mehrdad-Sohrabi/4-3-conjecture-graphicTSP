import Poly.DualRunAway
import Poly.TrimExit
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
open Gap.Source Gap.Slots Gap.Links Gap.Circle.Stem
variable {p q c : ↥(fiber k)} {s : Trio}

theorem dual_bypass (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (hl : X.LinkedExits k) (hr : Region (subGraph d C k s) p q)
    (hp : ∃ e ∈ X.outs k, X.a e = p.val) (hq : ∃ e ∈ X.outs k, X.a e = q.val) :
    let D := localDrop (job d C r) w (name d C k) s
    Missing.Bypass (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val) (fiber k) := by
  intro D v hv x hx y hy hne hne' U hu
  have hc (i) (hi : ((encoding h hw).idx i).val ∉ D) (ha : X.a i ≠ v) (hb : X.b i ≠ v) :
      X.a i ∈ U ↔ X.b i ∈ U := hu ⟨i,hi⟩ ha hb
  let P := fun i : ↥(fiber k) => i.val ∈ U
  let z : ↥(fiber k) := ⟨v,hv⟩
  apply avoid_all (z:=z) hr P _ _ ⟨x,hx⟩ ⟨y,hy⟩ (mt (congrArg Subtype.val) hne)
    (mt (congrArg Subtype.val) hne')
  · intro i j hi hj he
    obtain ⟨e,he,hij⟩ := (sub_live h hw r k s i j).mp he
    have hi' : i.val ≠ v := Subtype.val_injective.ne hi
    have hj' : j.val ≠ v := Subtype.val_injective.ne hj
    have := hc e he (by grind) (by grind)
    unfold P
    grind
  intro hi
  obtain ⟨e,he,he'⟩ := hp
  obtain ⟨f,hf,hf'⟩ := hq
  have h₁ (i) (hh : i ∈ X.outs k) (hne : X.a i ≠ v) : X.a i ∈ U ↔ X.b i ∈ U := by
    have ht := (mem_filter.mp hh).2.2
    exact hc _ (fun hd => ht (mem_fiber.mpr (localDrop_inside h hw hd).2)) hne
      (fun ho => ht (ho.symm ▸ hv))
  unfold P
  rw [←he',←hf',h₁ _ he (by rw [he']; exact Subtype.val_injective.ne hi.1.symm),
    h₁ _ hf (by rw [hf']; exact Subtype.val_injective.ne hi.2.symm)]
  apply unified_exterior hl he hf
  intro i ha hb
  exact hc i (fun hd => ha (localDrop_inside h hw hd).1)
    (fun eq => ha ((congrArg C.owner eq).trans (mem_fiber.mp hv)))
    (fun eq => hb ((congrArg C.owner eq).trans (mem_fiber.mp hv)))

section Survive
variable {E : Type} [Fintype E] {a b : E → Fin n} {Z : Finset (Fin n)}
    {live : E → Prop} [DecidablePred live] {mask : E → Bool}
    {i j : Fin n} {e : E}
theorem retained_by (hl : ∀ e, a e ≠ b e) (hv : v ∈ Z)
    (hd : ∀ d, ¬ live d → a d ∈ Z ∧ b d ∈ Z)
    (hb : Missing.Bypass (fun d : Subtype live => a d.val) (fun d => b d.val) Z)
    (hm : ∀ d ∈ Missing.inner a b Z v, ∀ f ∈ Missing.inner a b Z v, mask d = mask f)
    (he : (Missing.inner (fun d : Subtype live => a d.val) (fun d => b d.val) Z v).Nonempty)
    (hs : Safe a b v mask) :
    Safe (fun d : Subtype live => a d.val) (fun d => b d.val) v (fun d => mask d.val) := by
  obtain ⟨e,f,i,j,h₁,h₂,h₃,h₄,h₅⟩ := hs
  obtain ⟨g,u,hu,hg,hi⟩ := retained_touch hl hv hd hb hm he h₃
  obtain ⟨z,y,hy,hz,hj⟩ := retained_touch hl hv hd hb hm he h₄
  exact ⟨g,z,u,y,hg.trans h₁,hz.trans h₂,hu,hy,fun S h =>
    (hi S h).symm.trans ((retained_outside hv hd hb h₅ S h).trans (hj S h))⟩
end Survive
end Poly.Layout.Physical.Remote
