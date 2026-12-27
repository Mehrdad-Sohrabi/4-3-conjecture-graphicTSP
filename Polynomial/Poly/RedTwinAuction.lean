import Poly.RedTwinExterior
import Poly.RedTwinPrice

/-! # Combining the two patch tickets and the actual exterior lottery -/
namespace Poly.Unlock.RedTwin
open Finset Gap Gap.Links Gap.Labelled Gap.Terminal
open Poly.Unlock.Patches Poly.Unlock.Seam
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {s t : V} {f : V → ℕ}
    {A B : E → V} {R : E → Bool} {S T : Finset V} {u v : ↥S} {x y : ↥T} {j k l m : E}
    [Fintype I] {w : I → ℝ} {C : I → E → Bool} {D : I → Bool}
    {n : ℕ} {e : Fin n ≃ V} {W : Trim.Rows} {K H : List ℕ} {F Y : Trim.Pair}

theorem printed (h₁ : Ticket e G W S u v K F) (h₂ : Ticket e G W T x y H Y)
    {M : Trim.Rows} (hm : M ∈ initial (W,coords e s,coords e t)) :
    Patches.erase W.length M K H ∈ menus (W,coords e s,coords e t) := by
  unfold menus Patches.via
  apply List.mem_flatMap.mpr
  refine ⟨M,hm,?_⟩
  unfold Patches.mask
  apply List.mem_map.mpr
  refine ⟨((K,select F true),(H,select Y true)),?_,rfl⟩
  unfold Patches.couples
  exact List.mem_flatMap.mpr ⟨_,h₁.listed true,List.mem_map.mpr ⟨_,h₂.listed true,rfl⟩⟩

theorem auction (ho : Rotor G L s t f A B R) (h : Ledger G s t A B R I w C D)
    (hd : Disjoint S T) (hs : s ∉ S) (ht : t ∉ S) (hs' : s ∉ T) (ht' : t ∉ T)
    (h₁ : Gate A B S u v j k) (h₂ : Gate A B T x y l m)
    (hu : Ticket e G W S u v K F) (hx : Ticket e G W T x y H Y)
    (hW : Trim.Codes W (G.comap e)) {M : I → Trim.Rows}
    (hm : ∀ i, M i ∈ initial (W,coords e s,coords e t))
    (hr : ∀ i, back e (M i) = matrix A B (copies R (C i))) :
    Table e G s t (run (W,coords e s,coords e t)) := by
  have he (i) : back e (Patches.erase W.length (M i) K H) =
      Patches.outside S T (matrix A B (copies R (C i))) := by
    rw [read_erase hW hu.numbering hx.numbering,hr]
  apply Patches.ready (w:=w) (M:=fun i => Patches.erase W.length (M i) K H)
    (p:=fun i => C i j) (q:=fun i => C i l) (d:=D) hu hx hW
  refine ⟨h.nonneg,h.unit,h.single j,h.single l,h.target,fun i => printed hu hx (hm i),?_,?_,?_⟩
  · intro i
    rw [he]
    exact Patches.exterior S T (h.valid i)
  · intro i z
    rw [he]
    exact h.parity (fun e => (ho.adj e).ne) hd hs ht hs' ht' h₁ h₂ i z
  simp only [he]
  exact (h.mean S T).trans_le (ho.budget hd hs ht hs' ht' h₁ h₂)

end Poly.Unlock.RedTwin
