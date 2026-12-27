import Poly.RedRunSingle

/-! # Correctness of transferring the selected matrices -/
namespace Poly.Unlock.RedSingle
open Poly.Unlock.Seam Poly.Unlock.Basic
open Finset Gap Gap.Replacement Poly.Block Poly.Trim
open scoped Classical
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (e : W ≃ V) {p q : W} {c h : W → W → ℕ}

theorem exchange (ht : Tour (G.comap e) c) (ho : OpenTour (G.comap e) p q h)
    (hs : Gap.length c + 2*Gap.length h + 4 ≤ 4*(Fintype.card W : ℝ)) :
    Tour G (transport e c) ∧ OpenTour G (e p) (e q) (transport e h) ∧
      Gap.length (transport e c) + 2*Gap.length (transport e h) + 4 ≤ 4*(Fintype.card V : ℝ) := by
  refine ⟨⟨fun i j => ht.symm _ _,?_,?_,?_⟩,⟨fun i j => ho.symm _ _,?_,?_,?_⟩,?_⟩
  · intro i j h
    exact ht.supp _ _ (by simpa)
  · intro i
    rw [transport_deg];exact ht.even _
  · intro S hp hn
    unfold transport
    rw [relabel_cut]
    exact ht.conn _ hp.map (relabel_proper _ hn)
  · intro i j h
    exact ho.supp _ _ (by simpa)
  · intro i
    rw [transport_deg,ho.odd,e.symm_apply_eq,e.symm_apply_eq]
  · intro S hp hn
    unfold transport
    rw [relabel_cut]
    exact ho.conn _ hp.map (relabel_proper _ hn)
  rw [transport_length,transport_length,← Fintype.card_congr e]
  exact hs

theorem table_good {n : ℕ} {f : Fin n ≃ V} {s t : V} {z : Trim.Pair}
    (h : WeakTable f G s t z) : Good (G.comap f) (f.symm s) (f.symm t) z 4 := by
  have hg : G = (G.comap f).comap f.symm := by ext;simp
  have h' := exchange (G:=G.comap f) f.symm (c:=back f z.1) (h:=back f z.2) (p:=s) (q:=t)
    (hg ▸ h.1) (hg ▸ h.2.1) h.2.2
  have hb (B : Rows) : transport f.symm (back f B) = tourMatrix n B := by
    funext i j;simp [back,transport]
  simpa only [hb,Fintype.card_fin,Good,Nat.cast_ofNat] using h'

end Poly.Unlock.RedSingle
