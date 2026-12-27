import Poly.PairRunOdd
import Poly.PivotRunShield

/-! # The two effective ports of a terminal center -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Gap.Circle.Stem Gap.Missing Gap.Links Gap.Cover Gap.Ear.Wiring
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)} {z : ℝ}


/-- The cycle coordinates are taken from the ordinary member itself. -/
def CenterPair (X : Wiring C.packing G) (k : C.Piece) (a b : ↥(fiber k)) :=
  ActivePair X k a b ∧ (X.outs k).card = 2 ∧
  (X.outs k).image X.a = {a.val,b.val} ∧
  ∃ (ord : C.Ordinary k) (p q : Fin (fiber k).card),
    let W := C.ordinary_wheel ord
    W.atPos p = a ∧ W.atPos q = b ∧ (Circle.Close p q ∨ W.chord p q)

theorem center_pair (hrec : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk' : k ≠ r) (ht : Leaves d C w r k) (hk : C.Ordinary k)
    (e d' : ↥X.labels) (heq : X.outs k = {.inr e,.inr d'})
    (h : X.PairAt C.coordinates k e d') : ∃ a b, CenterPair X k a b := by
  let W := C.ordinary_wheel hk
  let p := W.port e.val
  let a := W.port d'.val
  unfold Wiring.PairAt at h
  rw [C.coordinates_ordinary hk] at h
  obtain ⟨hne,hp,hq,ha⟩ := h
  have he : part C.packing (X.start e) = k := (X.outgoing_iff k).mp (by rw [heq];simp)
  have hd : part C.packing (X.start d') = k := (X.outgoing_iff k).mp (by rw [heq];simp)
  have hpe : W.point p = X.a (.inr e) := X.port_start W _ he
  have had : W.point a = X.a (.inr d') := X.port_start W _ hd
  have hpa : W.point p ≠ W.point a := fun h => hne (W.atPos.injective (Subtype.ext h))
  have hne' : X.a (.inr e) ≠ X.a (.inr d') := by rwa [← hpe,← had]
  have hx := X.activate W C.subcubic hp
  by_cases hh : ∃ v ∈ fiber k, v ≠ W.point p ∧ v ≠ W.point a ∧ X.Active k v
  · obtain ⟨v,hv,h₁,h₂,hh⟩ := hh
    have hf : X.Free k := by
      refine ⟨v,hv,?_,X.one hk v hv,hh⟩
      simp [heq,← hpe,← had,h₁,h₂]
    have hs : X.Separate k := by
      intro i hi j hj
      change i ∈ X.outs k at hi
      change j ∈ X.outs k at hj
      simp only [heq,mem_insert,mem_singleton] at hi hj
      intro hh'
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · rfl
      · exact (hne' hh').elim
      · exact (hne' hh'.symm).elim
      rfl
    have houth : (X.outs k).card ≤ 2 := by rw [heq,card_pair (fun h => hne' (congrArg X.a h))]
    exfalso
    apply (Mandate.passed_over hrec hw (down hm.1 hm.2.1) hk' ht).1
    apply Mandate.round_bill (c:=base k) _ (not_plain hk) (by linarith)
    refine .inl ⟨not_plain hk,Mandate.free_at (not_plain hk) houth hs hf
      (e:=.inr e) (by simp [heq]) ?_⟩
    intro i hi _
    exact (X.one hk _ (mem_filter.mp hi).2.1).le
  push Not at hh
  have hc : (X.outs k).card = 2 := by
    rw [heq,card_pair (fun h => hne' (congrArg X.a h))]
  refine ⟨W.atPos p,W.atPos a,⟨W.atPos.injective.ne hne,hx,X.activate W C.subcubic hq,hh⟩,
    hc,?_,hk,p,a,rfl,rfl,?_⟩
  · rw [heq,image_insert,image_singleton,← hpe,← had]
  rcases ha with hc|hc|⟨t,h₁,h₂,ht'⟩
  · exact .inl hc
  · exact .inr hc
  exact (hh (W.point t) (W.atPos t).property (fun h => h₁ (W.atPos.injective (Subtype.ext h)))
      (fun h => h₂ (W.atPos.injective (Subtype.ext h))) (X.activate W C.subcubic ht')).elim

end Poly.Layout.Physical
