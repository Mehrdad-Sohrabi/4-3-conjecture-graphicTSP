import Poly.PairRunTable
/-! # The price on the actual two-state choice -/
namespace Poly.PairRun
open GraphicTSP Poly.Trim Poly.Block Poly.Weave Poly.Layout Poly.Layout.Dispatch
open Poly.Unlock Poly.Unlock.Register Poly.Unlock.Basic Poly.Unlock.Seam
open Gap Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k : C.Piece} {X : Ear.Wiring C.packing G} {w : Solution}
  {p : Layout.Input} {i : ℕ} {t : Trio}
variable {a b : ↥(fiber k)} {m : ℕ} {A : Rows} {u : Station}
variable {I : Type} [Fintype I] {weight : I → ℝ} {r : I → Common} {base : Fin n}
  {level : Fin n → ℕ}

theorem updated (z : Inside G (fiber k) u.1.1) (B : Trim.Pair)
    (hb' : Gap.length (back (numbering z) B.1) + 2 * Gap.length (back (numbering z) B.2) + m ≤ 4 * ((fiber k).card : ℝ))
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (ht : (∑ i, if state i then weight i else 0) = 2 / 3) :
    ∑ i, weight i * (3 * Register.charge z B (state i)) ≤ 4 * ((fiber k).card : ℝ) - m := by
  have hfalse : (∑ i, if state i = false then weight i else 0) = 1 / 3 := by
    have ha : (∑ i, if state i = false then weight i else 0) +
        (∑ i, if state i then weight i else 0) = 1 := by
      rw [← sum_add_distrib,← hw]
      exact sum_congr rfl (by intro i _;cases state i <;> simp)
    linarith
  rw [states_mean state weight (fun a => 3 * Register.charge z B a),Fintype.sum_bool,hfalse,ht]
  simp [Register.charge]
  linarith

theorem income (z : Inside G (fiber k) u.1.1) (hA : Codes A C.packing)
    (hz : ∀ i, Permitted G (fiber k) base level (r i) u)
    (hf : Full z C.packing) (ho : C.Ordinary k)
    (h₁ : u.1.2.1 = a.val.val) (h₂ : u.1.2.2.1 = b.val.val)
    (hn : a ≠ b) (hc : Credit (C:=C) k a b m)
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (ht : (∑ i, if state i then weight i else 0) = 2 / 3)
    (hp : ∀ i, ∀ v ∈ fiber k, Even (twoNeed u (state i) v.val + exitsAt (r i).2.2 v.val))
    {fee : ℝ} (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ fee) :
    Earns G (fiber k) base level r weight (enrichBy patch (A,u))
      (4 * ((fiber k).card : ℝ) - m + fee) := by
  let B := patch (question (A,u))
  have hd := Mandate.ordinary_degree ho
  have hg := Physical.ThinPair.bridgeless (C:=C) (k:=k) (a:=a) (b:=b) (.inl (hd a))
  have hs := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hB := weak_response z hA h₁ h₂ hn hg hs (hd a)
  obtain ⟨hb,hb'⟩ := patch_aux z hA ho hn hc _ hB
  refine ⟨fun i => 3 * (Register.charge z B (state i) + (pay (r i) u).length),
    fun i => eligible_weak z (hz i) hf h₁ h₂ hn hb (state i) (hp i),?_⟩
  simp only [mul_add,sum_add_distrib]
  refine add_le_add ?_ he
  exact updated z B hb' hw state ht

theorem announced {S : Finset (Fin n)} {fee : ℝ} (ht : t ∈ trials (vertices p.2 i))
    (hx : Earns G S base level r weight (prepBy patch p w i t) fee) :
    Earns G S base level r weight (station p w i) fee :=
  Earns.enlarge (v:=station p w i) hx rfl rfl (combined p w i t ht)
end Poly.PairRun
