import Poly.ArcRunBuild
/-! # Packing wheels and input matrices -/
namespace Poly.ArcRun
open Poly.Trim Gap Gap.Circle Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n t : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {k : C.Piece}
  {A : Rows} {p a : Fin (fiber k).card}

def Follows (W : Wheel G k) := ∀ i, C.packing.Adj (W.point i) (W.point (finRotate _ i))

theorem packed_wheel (ord : C.Ordinary k) : ∃ W : Wheel G k, Follows (C:=C) W := by
  have hcard : 3 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    have := C.ordinary_size ord
    omega
  have hc := (member_twoConnected C.subcubic k).connected hcard
  obtain ⟨m,e,he⟩ := Ear.cyclic hc (Layout.Mandate.ordinary_degree ord)
  have hn := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_coe] at hn
  subst m
  exact ⟨⟨C.ordinary_size ord,e,fun i => C.packing_host (he i),ord.2.2.1⟩,he⟩

def Offered (A : Rows) (e : Fin t ≃ ↥(fiber k)) (x y : ↥(fiber k)) :=
  ∃ B ∈ menu A, OpenTour (Wheel.localGraph G k) x y (Unlock.back e B) ∧
    2 * Gap.length (Unlock.back e B) + 6 ≤ 3 * ((fiber k).card : ℝ)

theorem Offered.swap {e : Fin t ≃ ↥(fiber k)} {x y : ↥(fiber k)}
    (h : Offered (C:=C) A e x y) : Offered (C:=C) A e y x := by
  obtain ⟨B,hB,ho,hc⟩ := h
  exact ⟨B,hB,⟨ho.symm,ho.supp,fun i => (ho.odd i).trans or_comm,ho.conn⟩,hc⟩

theorem shifted [NeZero (fiber k).card] (W : Wheel G k) (hw : Follows (C:=C) W) (p : Fin (fiber k).card) :
    let f := (Equiv.addLeft p).trans W.atPos
    (∀ i, (inside k).Adj (f i) (f (finRotate _ i))) ∧
    (∀ i, ((Wheel.localGraph G k).comap f).Adj i (finRotate _ i)) := by
  intro f
  have happly (x) : f x = W.atPos (p + x) := rfl
  constructor
  · intro i
    rw [happly,happly,← rotate_add]
    exact hw _
  intro i
  change G.Adj (f i).val (f _).val
  rw [happly,happly,← rotate_add]
  exact W.cycle _

lemma offset_card {q : ℕ} [NeZero q] {p a : Fin q} (ha : p ≠ a) :
    (arc 0 (a-p)).card = (arc p a).card := by
  have hne : 0 < a-p := by
    have := sub_ne_zero.mpr (Ne.symm ha)
    have := Fin.val_zero q
    omega
  unfold arc
  rw [ite_eq_left hne,Fin.card_Ico,Fin.val_zero,Nat.sub_zero,offset_val]
  split <;> split <;> simp only [card_compl,Fin.card_Ico,Fintype.card_fin] <;> omega

end Poly.ArcRun
