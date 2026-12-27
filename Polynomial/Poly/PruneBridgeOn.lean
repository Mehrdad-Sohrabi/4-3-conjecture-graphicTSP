import Poly.PruneBridgeSpec

/-! # Preservation of requests in redirected graphs after deletion -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Labelled Gap.Circle.Stem Poly.Outer.Pruned
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {k : C.Piece}
    {v : Fin n} {P : Fin n → Finset X.Wire}

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}


theorem not_moved (L : ∀ k, Option (X.Pivot k)) {e : X.Wire}
    (he : L (C.owner (X.a e)) = none) : Batch.source L e = X.a e := by
  change L (part C.packing (X.a e)) = none at he
  unfold Batch.source
  rw [he];split <;> rfl

theorem on_shift (L : ∀ k, Option (X.Pivot k))
    (hl : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hv : L (C.owner v) = none) {U : Finset (Fin n)}
    (hu : ∀ e : Live (encoding h hw) D, Batch.source L e.val ≠ v → X.b e.val ≠ v →
        (Batch.source L e.val ∈ U ↔ X.b e.val ∈ U))
    (e : X.Wire) : Batch.source L e ∈ U ↔ X.a e ∈ U := by
  let k := C.owner (X.a e)
  by_cases hm : L k = none
  · rw [not_moved L hm]
  have hk : C.owner v ≠ k := fun he => hm (he ▸ hv)
  let p (x : Fin n) := C.owner x = k ∧ x ∈ U
  have hc (x y : Fin n) (ha : (Contraction.core C.packing).Adj x y) : p x ↔ p y := by
    have he : C.owner x = C.owner y := (internal.mp ha).2
    by_cases hh : C.owner x = k
    · have hh' := he.symm.trans hh
      have hx : x ≠ v := fun he => hk (he ▸ hh)
      have hy : y ≠ v := fun he => hk (he ▸ hh')
      obtain ⟨i,hi⟩ := X.kept ha
      change X.a i = x ∧ X.b i = y ∨ X.a i = y ∧ X.b i = x at hi
      have h₁ : C.owner (X.a i) = k := by grind
      have h₂ : C.owner (X.b i) = k := by grind
      have hn : ((encoding h hw).idx i).val ∉ D := by
        intro hd
        have := hl i hd
        rw [h₁] at this
        exact hm this
      have hf := (Batch.valid L).fixed i (h₁.trans h₂.symm)
      have hi' : Batch.source L i ∈ U ↔ X.b i ∈ U := hu ⟨i,hn⟩
        (show Batch.source L i ≠ v by grind) (show X.b i ≠ v by grind)
      unfold p
      grind
    simp [p,← he,hh]
  have he : C.owner (Batch.source L e) = k := (Batch.valid L).same e
  have hh := constant (p:=p) hc ((Batch.valid L).same e)
  simpa [p,he,show C.owner (X.a e) = k from rfl] using hh

theorem on_preserve (L : ∀ k, Option (X.Pivot k))
    (hl : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hv : L (C.owner v) = none)
    {Q : Fin n → Finset (Live (encoding h hw) D)}
    (hq : OnlyAt Q (fun e => X.a e.val) (fun e => X.b e.val) v) :
    OnlyAt Q (fun e => Batch.source L e.val) (fun e => X.b e.val) v := by
  intro hh
  have hf := (Batch.valid L).still (mem_fiber.mpr (rfl : C.owner v = C.owner v)) (Batch.unchanged L hv)
  obtain ⟨hs,e,g,x,y,he,hg,hx,hy,ho⟩ := hq hh
  have lift {i : Live (encoding h hw) D} {z}
      (ht : Touch (fun e : Live (encoding h hw) D => X.a e.val) (fun e => X.b e.val) v i z) :
      ∃ u, Touch (fun e : Live (encoding h hw) D => Batch.source L e.val)
        (fun e => X.b e.val) v i u ∧ Outside (fun e : Live (encoding h hw) D => Batch.source L e.val)
        (fun e => X.b e.val) v u z := by
    change X.a i.val = v ∧ X.b i.val = z ∨ X.b i.val = v ∧ X.a i.val = z at ht
    rcases ht with ⟨ha,hb⟩ | ⟨hb,rfl⟩
    · exact ⟨_,.inl ⟨(hf _).mpr ha,hb⟩,fun _ _ => Iff.rfl⟩
    exact ⟨_,.inr ⟨hb,rfl⟩,fun U hu => on_shift L hl hv hu i.val⟩
  obtain ⟨x',hx',hxx⟩ := lift hx
  obtain ⟨y',hy',hyy⟩ := lift hy
  refine ⟨?_,e,g,x',y',he,hg,hx',hy',fun U hu => (hxx U hu).trans (Iff.trans ?_ (hyy U hu).symm)⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hs hi)).2.imp (hf _).mpr id⟩
  apply ho
  intro i ha hb
  exact (on_shift L hl hv hu i.val).symm.trans (hu i (mt (hf _).mp ha) hb)

end Poly.Layout.Physical.Remote
