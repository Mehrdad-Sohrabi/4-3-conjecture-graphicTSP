import Poly.MarkFullRim
import Poly.MarkRealize
import Poly.WeaveInstalled

/-! # Ordinary packing cycles with no active internal gates -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Poly.Weave


open Poly.Coupling.Physical Gap.Assembly
variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
  {u : Station} {r : I → Common} {v : Fin n} {rank : Fin n → ℕ}

open Poly.Unlock.Register
variable {A : Rows} 

theorem withRim_enlarges (k : C.Piece) (A : Rows) (h : Earns M (fiber k) v rank r p u c) :
    Earns M (fiber k) v rank r p (withRim (A,u)) c := by
  apply h.enlarge (v:=withRim (A,u)) rfl rfl
  intro x hx
  simp only [tables,withRim,register,List.mem_cons] at hx ⊢
  exact hx.imp_right fun h₁ => h₁.imp_right fun h₂ => h₂.imp_right fun h₃ =>
    h₃.imp_right fun h₄ => h₄.imp_right fun h₅ => .inr (.inr h₅)

theorem closed_earns (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hr : ∀ i, Permitted M (fiber k) v rank (r i) u)
    (hw : Gap.Accounts.Law X.a X.b p B) (he : X.Outlet k)
    (ht : ClosedSite X k c) (ho : C.Ordinary k)
    (z : Inside M (fiber k) u.1.1)
    (hf : Full z C.packing) (hp : Codes A C.packing) :
    Earns M (fiber k) v rank r p (withRim (A,u)) c := by
  obtain ⟨W,hzero,hc⟩ := ht
  obtain ⟨y,hy,hs⟩ := withRim_read z hf hp ho
  obtain ⟨ht,hl⟩ := closed_rim ho
  have hh := (external_mean hx z.sites hw he).trans (external_le X k)
  refine ⟨fun i => 3 * (Gap.length (Shore.m (inside k)) + (pay (r i) u).length),?_,?_⟩
  · intro i
    have hr' : Permitted M (fiber k) v rank (r i) (withRim (A,u)) :=
      ⟨z,(hr i).root,(hr i).crossing,(hr i).descends,(hr i).reserve⟩
    refine usable hr' (w:=y) hs hy ?_ ht.conn
    intro a
    have ha := (hx i).marked (B:=B i) (fun _ => rfl) a.val a.property (hw.even i a.val)
    have hm : Even (Accounts.marks X.a X.b (fiber k) (B i) a.val) := by
      apply X.quiet (B i) (hw.even i)
      intro hv hact
      obtain ⟨b,hb,_⟩ := X.physical_site W hv hact
      rw [hzero] at hb
      contradiction
    exact (ht.even a).add ((Nat.even_add.mp ha).mp hm)
  simp only [hl,mul_add,sum_add_distrib]
  rw [←sum_mul,hw.prob]
  linarith

end
end Poly.Layout.Mandate
