import Poly.PruneBridgeSpec

/-! # Preservation of requests in untouched members -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Labelled Gap.Circle.Stem Poly.Outer.Pruned
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {k : C.Piece}
    {v : Fin n} {P : Fin n → Finset X.Wire}

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}


theorem off_legal (L : ∀ k, Option (X.Pivot k)) (hq : OnlyAt P X.a X.b v) :
    OnlyAt (req L P) (Batch.source L) X.b v := by
  let k := C.owner v
  have hv : v ∈ fiber k := mem_fiber.mpr rfl
  unfold OnlyAt
  cases hh : L k with
  | none =>
    have hf := (Batch.valid L).still hv (Batch.unchanged L hh)
    have heq : inc (Batch.source L) X.b v = inc X.a X.b v := by simp only [Labelled.inc,hf]
    rw [same_req hh hv,heq]
    exact fun h => ⟨(hq h).1,(Batch.valid L).lift_safe C.subcubic hf (hq h).2⟩
  | some l =>
    rw [changed_req hh hv]
    exact l.legal (Batch.valid L) C.subcubic (Batch.moved L hh) v

theorem off_clean (L : ∀ k, Option (X.Pivot k))
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hv : ¬ HitMember h hw D (C.owner v)) {e : X.Wire}
    (he : Batch.source L e = v ∨ X.b e = v) :
    ((encoding h hw).idx e).val ∉ D := by
  intro hh
  apply hv
  refine ⟨e,hh,?_⟩
  rcases he with rfl|rfl
  · exact ((Batch.valid L).same e).symm
  exact hd e hh

theorem off_preserve (L : ∀ k, Option (X.Pivot k))
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hb : Bypass h hw D) (hv : ¬ HitMember h hw D (C.owner v))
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
    obtain ⟨i,hi,_,hai,hbi,hcross⟩ := hb m hm U (by tauto) m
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

end Poly.Layout.Physical.Remote
