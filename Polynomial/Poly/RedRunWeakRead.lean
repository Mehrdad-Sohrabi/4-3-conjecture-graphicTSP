import Poly.RedRunWeak

/-! # Physical interpretation of the additional weak rows -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block
open scoped Classical
variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Common} {u : Station} {base : Fin n} {level : Fin n → ℕ}
    {s t : ↥S} {A : Rows} (z : Inside G S u.1.1)

open Gap.Adaptive Gap.Slots Gap.Shore Poly.Unlock.Basic
lemma red_weak_response (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (hne : s ≠ t) (hg : ConnectedOn (Blocks.part M S) univ 2) (hd : Subcubic (Blocks.part M S))
    (h₂ : (neigh (Blocks.part M S) s).card = 3) (hr : Removable (Blocks.part M S) s) :
    WeakTable (numbering z) (Blocks.part M S) s t (redWeak (question (A,u))) := by
  have hz : Codes A (M.comap (Equiv.refl (Fin n))) := hA
  have hc := (locate_station z).codes hz
  have he : Poly.Unlock.Seam.pos u.1.1.verts (u.1.2.1,u.1.2.2.1) =
      (coords (numbering z) s,coords (numbering z) t) := by
    rw [hs,ht];exact pos_eq (locate_station z) s t
  simp only [question,he]
  exact red_weak_deleting hc hg hd hne h₂ hr

variable {I : Type} [Fintype I] {weight : I → ℝ} {r : I → Common}

theorem red_earns_weak (hz : ∀ i, Permitted G S base level (r i) u)
    (hf : Full z M) (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (hne : s ≠ t) (hg : ConnectedOn (Blocks.part M S) univ 2) (hd : Subcubic (Blocks.part M S))
    (h₂ : (neigh (Blocks.part M S) s).card = 3) (hr : Removable (Blocks.part M S) s)
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (hm : (∑ i, if state i then weight i else 0) = 2 / 3)
    (hp : ∀ i, ∀ v ∈ S, Even (twoNeed u (state i) v.val + Weave.exitsAt (r i).2.2 v.val))
    {b : ℝ} (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base level r weight (enrichBy redWeak (A,u)) (4 * (S.card : ℝ) - 4 + b) := by
  let B := redWeak (question (A,u))
  have hb := red_weak_response z hA hs ht hne hg hd h₂ hr
  refine ⟨fun i => 3 * (Register.charge z B (state i) + (pay (r i) u).length),
    fun i => eligible_weak z (hz i) hf hs ht hne hb (state i) (hp i),?_⟩
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (price_weak z hb hw state hm) he

end Poly.Layout.Physical
