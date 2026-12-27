import Poly.PairRunParity
/-! # Using the closed cycle and the open row together -/
namespace Poly.PairRun
open GraphicTSP Poly.Trim Poly.Block Poly.Weave Poly.Layout Poly.Layout.Dispatch
open Poly.Unlock Poly.Unlock.Register Poly.Unlock.Basic Poly.Unlock.Seam
open Gap Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k : C.Piece} {X : Ear.Wiring C.packing G} {w : Solution}
  {p : Layout.Input} {i : ℕ} {t : Trio}

def patch (r : Route) : Trim.Pair := (Mandate.solid r.1,(weak r).2)

lemma six {α : Type} {x a b c d e t u : α} {xs : List α}
    (h : x ∈ a :: b :: c :: d :: e :: t :: xs) :
    x = t ∨ x ∈ a :: b :: c :: d :: e :: u :: xs := by
  simp only [List.mem_cons] at h ⊢
  tauto

lemma split_row {x : List ℕ} (u : Station) (A : Rows) (B : Trim.Pair)
    (h : x ∈ tables (Register.register u (A,B.2))) :
    x = encodeRow u.1.1 A ∨ x ∈ tables (Register.register u B) := by
  unfold tables Register.register at h ⊢
  exact six h

lemma combined (p : Layout.Input) (w : Solution) (i : ℕ) (t : Trio)
    (ht : t ∈ trials (vertices p.2 i)) :
    tables (prepBy patch p w i t) ⊆ tables (station p w i) := by
  intro x hx
  have hc : x ∈ tables (prepBy weak p w i t) → x ∈ (rawStation p w i).2.2 := by
    intro he
    have hb : x ∈ groupBy weak p w i := List.mem_flatMap.mpr ⟨t,ht,he⟩
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hb)))
  have hh : x = encodeRow (room p i)
      (Mandate.solid (question (packing p.2,install p w i t)).1) ∨ x ∈ tables (prepBy weak p w i t) := by
    exact split_row (install p w i t) (Mandate.solid (question (packing p.2,install p w i t)).1)
      (weak (question (packing p.2,install p w i t))) hx
  have hit : x ∈ (station p w i).2.2 := by
    rcases hh with hh|hh
    · exact List.mem_cons.mpr (.inl hh)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hc hh))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit))))

def Credit (k : C.Piece) (a b : ↥(fiber k)) (m : ℕ) :=
  m = 4 ∨ (m = 5 ∧ Misses (Contraction.inside k) a b) ∨
   (m = 6 ∧ Misses (Contraction.inside k) a b ∧ Even (Fintype.card ↥(fiber k)))

variable {a b : ↥(fiber k)} {m : ℕ} {A : Rows} {u : Station}

theorem patch_aux (z : Inside G (fiber k) u.1.1) (hA : Codes A C.packing)
    (ho : C.Ordinary k)
    (hn : a ≠ b) (hc : Credit (C:=C) k a b m) :
    ∀ B : Trim.Pair, WeakTable (numbering z) (Contraction.inside k) a b B →
    let R : Trim.Pair := (Mandate.solid (question (A,u)).1,B.2)
    WeakTable (numbering z) (Contraction.inside k) a b R ∧
    Gap.length (back (numbering z) R.1) + 2 * Gap.length (back (numbering z) R.2) + m ≤
      4 * ((fiber k).card : ℝ) := by
  intro B hB R
  obtain ⟨he,hh,hp⟩ := hB
  have ht : 2 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    have := C.ordinary_size ho
    omega
  have hk := rounded ht hn he hh hp hc
  have hq : back (numbering z) R.1 = Shore.m (Contraction.inside k) :=
    Mandate.solid_read _ ((locate_station z).codes
      (show Codes A (C.packing.comap (Equiv.refl (Fin n))) from hA))
  obtain ⟨hT,hL⟩ := Mandate.closed_rim ho
  rw [Fintype.card_coe] at hk
  have h₀ : 4 ≤ (m : ℝ) := by
    rcases hc with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  refine ⟨⟨by rw [hq];exact hT,hh,?_⟩,?_⟩
  · rw [hq,hL,Fintype.card_coe]
    exact le_trans (add_le_add le_rfl h₀) hk
  rw [hq,hL]
  exact hk

end Poly.PairRun
