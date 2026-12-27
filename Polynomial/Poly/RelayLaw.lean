import Poly.RelayMove

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Weave.Hybrid Poly.Coupling.Stack Poly.Coupling.Stack.Bits

noncomputable def recovered (L : ∀ k, Option (X.Pivot k)) (P : Fin n → Finset X.Wire) (v : Fin n) :=
  match L (C.owner v) with
  | none => P v
  | some l => if v = X.a l.e then X.outs (C.owner v) else ∅

theorem rec_same (hl : L k = none) (hv : v ∈ fiber k) :
    recovered L P v = P v := by
  have he : C.owner v = k := mem_fiber.mp hv
  subst k
  simp only [recovered,hl]

theorem rec_changed {l : X.Pivot k} (hl : L k = some l) (hv : v ∈ fiber k) :
    recovered L P v = if v = X.a l.e then X.outs k else ∅ := by
  have he : C.owner v = k := mem_fiber.mp hv
  subst k
  simp only [recovered,hl]

variable {p : Coupling.Law (List Bool)} {f : List Bool → List Bool}
    {h : Recorded d C} {hw : Written d C X w} {ho : Downward X} {hL : Oriented h hw r S L}

theorem rec_bits {F : C.Piece → Idx p → X.Wire → Bool}
    (hp : Bundle P X.a X.b)
    (hF : ∀ k, L k = none → F k = (encoding h hw).row p)
    (hv : (recovered L P v).Nonempty) :
    recovered L P v = req L P v ∧
      ∀ e ∈ recovered L P v, ∀ i, Batch.restore (X:=X) ((encoding h hw).row p) F i e =
        (encoding h hw).row p i e := by
  have hv' : v ∈ fiber (C.owner v) := mem_fiber.mpr rfl
  cases hl : L (C.owner v) with
  | none =>
    rw [rec_same hl hv',same_req hl hv']
    rw [rec_same hl hv'] at hv
    exact ⟨rfl,fun e he => Batch.still_bit L hF hl hv' ((hp v hv).1 he)⟩
  | some l =>
    rw [rec_changed hl hv'] at hv
    have hen : v = X.a l.e := by
      by_contra hn
      simp [hn] at hv
    rw [rec_changed hl hv',changed_req hl hv',Pivot.request,ite_eq_left hen,ite_eq_left hen]
    refine ⟨rfl,?_⟩
    intro e he i
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    have hne : part C.packing (X.a e) ≠ part C.packing (X.b e) :=
      fun h => hb (mem_fiber.mpr (h.symm.trans (mem_fiber.mp ha)))
    rw [Batch.restore,ite_eq_right hne]

theorem reconstitute {F : C.Piece → Idx p → X.Wire → Bool}
    (hp : Bundle P X.a X.b) (hz : Outer.Bundled (code ho hL) (req L P) p)
    (hf : ∀ x, (f x).length = (graph (graphInput G,d) w.1).edges.length)
    (hm : ∀ k e, X.a e ∈ fiber k → Circle.Marginal (weight p) (fun i => F k i e) (2/3))
    (he : ∀ k i v, v ∈ fiber k →
      (Even (Accounts.marks X.a X.b (fiber k) (F k i) v) ↔
        Even (Redirect.across X X.a v ((encoding h hw).row p i))))
    (hF : ∀ k, L k = none → F k = (encoding h hw).row p)
    (hb : ∀ i, (fun e => (f (state p i)).getD ((encoding h hw).idx e).val false) =
      Batch.restore (X:=X) ((encoding h hw).row p) F i) :
    Outer.Bundled (encoding h hw) (recovered L P) (p.map f) := by
  have hw' := law hz
  refine move_law hz.bitLaw.valid hf hb ⟨hw'.pos,hw'.prob,Batch.even_restore he,?_⟩ ?_ ?_
  · intro e
    by_cases hs : part C.packing (X.a e) = part C.packing (X.b e)
    · simpa only [Batch.restore,ite_eq_left hs] using
        (show (∑ i, if F (part C.packing (X.a e)) i e then weight p i else 0) = 2 / 3 from
          hm _ e (mem_fiber.mpr rfl))
    simpa only [Batch.restore,ite_eq_right hs] using hw'.marginal e
  · intro i v hv
    obtain ⟨hs,ht⟩ := rec_bits hp hF (v:=v) (card_pos.mp (by omega))
    obtain ⟨e,he,hb'⟩ := hz.hits i v (by rw [←hs,hv])
    rw [←hs] at he
    exact ⟨e,he,(ht _ he i).trans hb'⟩
  intro v hv
  obtain ⟨hs,ht⟩ := rec_bits hp hF hv
  have hh := hz.frequencies v (hs ▸ hv)
  rw [←hs] at hh
  refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hh
  have hfl : flag (recovered L P v) (Batch.restore (X:=X) ((encoding h hw).row p) F i) =
      flag (recovered L P v) ((encoding h hw).row p i) := by
    unfold flag
    have hz' : (recovered L P v).filter (fun e => Batch.restore (X:=X) ((encoding h hw).row p) F i e) =
        (recovered L P v).filter (fun e => (encoding h hw).row p i e) := by
      apply filter_congr
      intro e he
      rw [ht e he i]
    rw [hz']
  rw [hfl]
  rfl

end Poly.Layout.Physical.Remote
