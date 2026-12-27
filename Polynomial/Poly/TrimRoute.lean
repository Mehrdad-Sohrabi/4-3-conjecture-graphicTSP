import Poly.TrimBridge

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
open Poly.Outer.Pruned
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
theorem other_detour (L : ∀ k, Option (X.Pivot k))
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hb : Detour h hw D) (hv : ¬ HitMember h hw D (C.owner v))
    (hq : OnlyAt P (Batch.source L) X.b v) :
    OnlyAt (Outer.Pruned.restrict (encoding h hw) D P) (fun e => Batch.source L e.val) (fun e => X.b e.val) v := by
  intro hv'
  have hm : (P v).Nonempty := by
    obtain ⟨e,he⟩ := hv'
    exact ⟨e.val,(mem_filter.mp he).2⟩
  obtain ⟨hh,e,g,x,y,he,hg,hx,hy,ho⟩ := hq hm
  have h₁ := off_clean L hd hv (e:=e) (hx.imp And.left And.left)
  have h₂ := off_clean L hd hv (e:=g) (hy.imp And.left And.left)
  refine ⟨fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hh (mem_filter.mp hf).2)).2⟩,
    ⟨e,h₁⟩,⟨g,h₂⟩,x,y,?_,?_,hx,hy,?_⟩
  · simpa [Outer.Pruned.restrict] using he
  · simpa [Outer.Pruned.restrict] using hg
  intro U hu
  apply ho
  intro m ha hb'
  by_cases hm : ((encoding h hw).idx m).val ∈ D
  · rw [(Batch.valid L).fixed m (hd m hm)]
    by_contra hn
    obtain ⟨i,hi,_,hai,hbi,hcross⟩ := hb m hm U (by tauto) m (fun h => (h hm).elim)
    have hw : C.owner (X.a i) = C.owner (X.b i) := (mem_fiber.mp hai).trans (mem_fiber.mp hbi).symm
    have hh : C.owner (X.a m) ≠ C.owner v := fun he => hv ⟨m,hm,he⟩
    have hne : Batch.source L i ≠ v :=
      fun he => hh ((mem_fiber.mp hai).symm.trans
        (((Batch.valid L).same i).symm.trans (congrArg C.owner he)))
    have hne' : X.b i ≠ v :=
      fun he => hh ((mem_fiber.mp hbi).symm.trans (congrArg C.owner he))
    have ht : Batch.source L i ∈ U ↔ X.b i ∈ U := hu ⟨i,hi⟩ hne hne'
    rw [(Batch.valid L).fixed i hw] at ht
    tauto
  exact hu ⟨m,hm⟩ ha hb'


private lemma separate {p q : Prop} (h : ¬(p ↔ q)) : p ↔ ¬q := by tauto
private lemma clash {p q : Prop} (h : p ↔ ¬q) (g : p ↔ q) : False := by tauto

theorem patch_detour {D' : List ℕ}
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hb : Detour h hw D) (hv : v ∈ fiber k)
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
    obtain ⟨i,hi,_,hai,hbi,hcross⟩ := hb m.val hm U (separate hn) m.val (fun h => (h hm).elim)
    have hh := in_k hm m.property
    have hne : X.a i ≠ v :=
      fun he => hh ((mem_fiber.mp hai).symm.trans ((congrArg C.owner he).trans howner))
    have hne' : X.b i ≠ v :=
      fun he => hh ((mem_fiber.mp hbi).symm.trans ((congrArg C.owner he).trans howner))
    have ht : X.a i ∈ U ↔ X.b i ∈ U := hu ⟨i,hi⟩ hne hne'
    exact clash hcross ht
  exact hu ⟨m.val,hm⟩ ha hb'


theorem detour_bundle (L : ∀ k, Option (X.Pivot k))
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hb : Detour h hw D)
    (hl : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hq : ∀ v, ¬ HitMember h hw D (C.owner v) → OnlyAt P X.a X.b v)
    (hs : ∀ v, HitMember h hw D (C.owner v) →
      OnlyAt (Outer.Pruned.restrict (encoding h hw) D P) (fun e => X.a e.val) (fun e => X.b e.val) v) :
    Bundle (Outer.Pruned.restrict (encoding h hw) D (req L P))
      (fun e => Batch.source L e.val) (fun e => X.b e.val) := by
  intro v
  by_cases hv : HitMember h hw D (C.owner v)
  · obtain ⟨e,he,he'⟩ := hv
    have hn := hl e he
    rw [he'] at hn
    have heq : Outer.Pruned.restrict (encoding h hw) D (req L P) v =
        Outer.Pruned.restrict (encoding h hw) D P v := by
      unfold Outer.Pruned.restrict
      rw [same_req hn (mem_fiber.mpr rfl)]
    rw [heq]
    exact on_preserve L hl hn (hs v ⟨e,he,he'⟩)
  exact other_detour L hd hb hv (off_legal L (hq v hv))



end Poly.Layout.Physical.Remote
