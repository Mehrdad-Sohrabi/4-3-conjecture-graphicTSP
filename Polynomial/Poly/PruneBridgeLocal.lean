import Poly.PruneBridgeSpec

/-! # Lifting local requests to the simultaneous deletion -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Labelled Gap.Circle.Stem Poly.Outer.Pruned
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {k : C.Piece}
    {v : Fin n} {P : Fin n → Finset X.Wire}

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}


private lemma separate {p q : Prop} (h : ¬(p ↔ q)) : p ↔ ¬q := by tauto
private lemma clash {p q : Prop} (h : p ↔ ¬q) (g : p ↔ q) : False := by tauto

theorem local_preserve {D' : List ℕ}
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hb : Bypass h hw D) (hv : v ∈ fiber k)
    (hs : ∀ e, ((encoding h hw).idx e).val ∈ D' → ((encoding h hw).idx e).val ∈ D)
    (he : ∀ e, C.owner (X.a e) = k → ((encoding h hw).idx e).val ∈ D →
      ((encoding h hw).idx e).val ∈ D')
    (hq : OnlyAt (Outer.Pruned.restrict (encoding h hw) D' P)
      (fun e => X.a e.val) (fun e => X.b e.val) v) :
    OnlyAt (Outer.Pruned.restrict (encoding h hw) D P)
      (fun e => X.a e.val) (fun e => X.b e.val) v := by
  let up (e : Live (encoding h hw) D) : Live (encoding h hw) D' :=
    ⟨e.val,mt (hs _) e.property⟩
  have howner := mem_fiber.mp hv
  have in_k {e : X.Wire} (hg : ((encoding h hw).idx e).val ∈ D)
      (hq : ((encoding h hw).idx e).val ∉ D') : C.owner (X.a e) ≠ k := fun hh => hq (he e hh hg)
  have survive {e : Live (encoding h hw) D'} (hi : X.a e.val = v ∨ X.b e.val = v) :
      ((encoding h hw).idx e.val).val ∉ D := by
    intro h
    apply in_k h e.property
    rcases hi with he|he
    · exact (congrArg C.owner he).trans howner
    exact (hd _ h).trans ((congrArg C.owner he).trans howner)
  intro hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hsub,e,g,x,y,he',hg',hx,hy,ho⟩ := hq
    ⟨up i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩
  have h₁ := survive (e:=e) (hx.imp And.left And.left)
  have h₂ := survive (e:=g) (hy.imp And.left And.left)
  refine ⟨?_,⟨e.val,h₁⟩,⟨g.val,h₂⟩,x,y,?_,?_,hx,hy,?_⟩
  · intro f hf
    have hh : up f ∈ Outer.Pruned.restrict (encoding h hw) D' P v :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hsub hh)).2⟩
  · simpa [Outer.Pruned.restrict] using he'
  · simpa [Outer.Pruned.restrict] using hg'
  intro U hu
  apply ho
  intro m ha hb'
  by_cases hm : ((encoding h hw).idx m.val).val ∈ D
  · change X.a m.val ∈ U ↔ X.b m.val ∈ U
    by_contra hn
    obtain ⟨i,hi,_,hai,hbi,hcross⟩ := hb m.val hm U (separate hn) m.val
    have hh := in_k hm m.property
    have hne : X.a i ≠ v :=
      fun he => hh ((mem_fiber.mp hai).symm.trans ((congrArg C.owner he).trans howner))
    have hne' : X.b i ≠ v :=
      fun he => hh ((mem_fiber.mp hbi).symm.trans ((congrArg C.owner he).trans howner))
    have ht : X.a i ∈ U ↔ X.b i ∈ U := hu ⟨i,hi⟩ hne hne'
    exact clash hcross ht
  exact hu ⟨m.val,hm⟩ ha hb'

end Poly.Layout.Physical.Remote
