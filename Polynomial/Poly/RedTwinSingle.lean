import Poly.RedTwinSinglePrice
import Poly.RedTwinRows
import Poly.RedRunSingleReady

/-! # One detached patch improves a cubic pair to a weak terminal table -/
namespace Poly.Unlock.RedSingle
open Finset Gap Gap.Links Gap.Labelled Gap.Terminal
open Poly.Unlock.RedTwin Poly.Unlock.Patches Poly.Unlock.Seam
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {s t : V} {f : V → ℕ}
    {A B : E → V} {R : E → Bool} {S : Finset V} {u v : ↥S} {j k : E}
    [Fintype I] {w : I → ℝ} {C : I → E → Bool} {D : I → Bool}
    {n : ℕ} {e : Fin n ≃ V} {W : Trim.Rows} {K : List ℕ} {F : Trim.Pair}

theorem auction (ho : Rotor G L s t f A B R) (h : Ledger G s t A B R I w C D)
    (hs : s ∉ S) (ht : t ∉ S) (h₁ : Gate A B S u v j k) (hu : Ticket e G W S u v K F)
    (hW : Trim.Codes W (G.comap e)) {M : I → Trim.Rows}
    (hm : ∀ i, M i ∈ RedTwin.initial (W,coords e s,coords e t))
    (hr : ∀ i, back e (M i) = matrix A B (copies R (C i))) :
    Basic.WeakTable e G s t (RedSingle.run (W,coords e s,coords e t)) := by
  have he (i) : back e (Patches.erase W.length (M i) K []) =
      Patches.outside S ∅ (matrix A B (copies R (C i))) := by
    rw [read_erase hW hu.numbering (vacant e),hr]
  apply RedSingle.ready (w:=w) (M:=fun i => Patches.erase W.length (M i) K [])
    (p:=fun i => C i j) (d:=D) hu hW
  refine ⟨h.nonneg,h.unit,h.single j,h.target,fun i => RedSingle.printed hu (hm i),?_,?_,?_⟩
  · intro i
    rw [he]
    exact Patches.exterior S ∅ (h.valid i)
  · intro i z
    rw [he]
    exact h.single_parity (fun e => (ho.adj e).ne) hs ht h₁ i z
  simp only [he]
  exact (h.mean S ∅).trans_le (ho.single_budget hs ht h₁)

open Gap.Shore Gap.Slots

theorem supplied (hA : Trim.Codes W (G.comap e)) (hb : ConnectedOn G univ 2)
    (hd : Subcubic G) (hst : s ≠ t) (h₃ : (neigh G s).card = 3)
    (hs : s ∉ S) (ht : t ∉ S) (hc : Shore.d G S = 2)
    (he : Detached.Realized e G S (Detached.list W)) :
    Basic.WeakTable e G s t (RedSingle.run (W,coords e s,coords e t)) := by
  obtain ⟨a,b,f,R,I,i,w,C,D,M,ho,hl,hm,hr⟩ := RedTwin.available e hA hb hd hst h₃
  obtain ⟨u,v,o,p,huv,ho',hp,hou,hpv,K,F,tk⟩ := Patches.draw he
  obtain ⟨j,k,hjk⟩ := ho.gate hs ht hc huv ho' hp hou hpv
  exact RedSingle.auction ho hl hs ht hjk tk hA hm hr

end Poly.Unlock.RedSingle
