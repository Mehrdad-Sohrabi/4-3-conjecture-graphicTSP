import Poly.SortedAdmit

/-! # Every accepted ordered piece has the advertised price -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
open Gap.Ear.Wiring

theorem passed (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hp : Pass d C w r k) (hn : ¬Contraction.Plain k) (he : Records h hw r k P) :
    Mandate.Certified G X.a X.b (fiber k) X.level (decide (k = r)) (limit r k) P := by
  exact (tape h hw).from_total (fits h hw ho k) X.physical
    (X.member k C.subcubic (three k hn)) he hp.1 hp.2

theorem skipped (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hf : name d C k ∈ declined (job d C r) w) :
    ¬ Mandate.Price X k (decide (k = r)) (limit r k) := by
  obtain ⟨hn,hp⟩ := (declining h).mp hf
  rintro (⟨_,ht⟩|⟨v,hv,_⟩)
  · exact hp ((tape h hw).comparison (fits h hw ho k) (X.member k C.subcubic (three k hn)) ht)
  have h3 := three k hn
  rw [hv,card_singleton] at h3
  omega

theorem early (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hf : name d C k ∉ declined (job d C r) w)
    (ht : Contraction.Plain k → Mandate.Price X k (decide (k = r)) (limit r k))
    (he : Records h hw r k P) :
    Mandate.Certified G X.a X.b (fiber k) X.level (decide (k = r)) (limit r k) P := by
  by_cases hn : Contraction.Plain k
  · exact (tape h hw).cover_rule (fits h hw ho k) (ht hn) he
  exact passed h hw ho (Classical.byContradiction fun hp => hf ((declining h).mpr ⟨hn,hp⟩)) hn he

end Poly.Layout.Physical
