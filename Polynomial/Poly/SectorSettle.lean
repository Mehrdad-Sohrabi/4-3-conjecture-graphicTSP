import Poly.SectorWin
import Poly.OrderDraft
import Poly.QuietSheetSpec
import Gap.AccountsAppend
import Poly.ScopeKept

namespace Poly.Layout.Mandate
open Finset Gap Gap.Assembly Gap.Accounts Gap.Labelled Gap.Missing Gap.Circle.Stem Poly.Outer.Direct
open scoped Classical

variable {n : ℕ} {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]
    {G : SimpleGraph (Fin n)} {a b A B : E → Fin n} {f rank : Fin n → ℕ}
    {S R U Z : Finset (Fin n)} {P : Fin n → Finset E} {C : I → E → Bool}
    {p : I → ℝ} {D F : I → Piece (Fin n)} {c d : ℝ}


open Poly.Weave.Wide.Patched Poly.Layout.Physical.Remote
variable {x : I → List Bool} {L : List Sheet} {s : Sheet}

variable (h : Oriented G a b A B S R f rank P p C)
include h

theorem Oriented.settle (hz : Z ⊆ S) (hq : Sector G A B S R Z f rank p C
    (fun i => delta L (x i) (charged A B S (C i))) (2 * (bill Z A P : ℝ) - 2 * L.length))
    (hc : 2 * (bill S A P : ℝ) ≤ c + 2 * L.length) : Won G a b S R rank p C x L c := by
  have hu := h.direct (show S \ Z ⊆ S from sdiff_subset)
  have he := hq.combine hu (show Disjoint Z (S \ Z) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset hz] at he
  simp only [add_zero] at he
  have hb : bill Z A P + bill (S \ Z) A P = bill S A P := by
    unfold bill
    rw [add_comm,sum_sdiff hz]
  have hb' : (bill Z A P : ℝ) + bill (S \ Z) A P = bill S A P := by exact_mod_cast hb
  apply Won.flip h.flip
  apply sector_won he
  linarith

theorem Oriented.settle_list (hl : SplitList L)
    (hw : ∀ s ∈ L, Win G A B S R f rank P p C x s)
    (hc : 2 * (bill S A P : ℝ) ≤ c + 2 * L.length) : Won G a b S R rank p C x L c := by
  rcases hl with rfl|⟨s,rfl⟩|⟨s,t,rfl,hdis⟩
  · apply Won.flip h.flip
    exact sector_won (x:=x) (L:=[]) (h.direct Subset.rfl) (by simpa using hc)
  · obtain ⟨Z,hz,_,ht⟩ := hw s (by simp)
    apply h.settle hz _ hc
    have he : (fun i => delta [s] (x i) (charged A B S (C i))) =
        (fun i => increment s (x i) (charged A B S (C i))) := by funext i u v; simp
    rw [he]
    simpa using ht

  obtain ⟨Z,hz,hn,hs⟩ := hw s (by simp)
  obtain ⟨U,hu,hn',ht⟩ := hw t (by simp)
  have hd : Disjoint Z U := disjoint_left.mpr (fun {i} hi hj =>
    hdis _ ((hn _).mpr hi) ((hn' _).mpr hj))
  have hh := hs.combine ht hd
  have he : (fun i => delta [s,t] (x i) (charged A B S (C i))) =
      (fun i u v => increment s (x i) (charged A B S (C i)) u v +
        increment t (x i) (charged A B S (C i)) u v) := by funext i u v; simp
  have hb : bill (Z ∪ U) A P = bill Z A P + bill U A P := sum_union hd
  apply h.settle (union_subset hz hu) _ hc
  rw [he,hb,Nat.cast_add]
  convert hh using 1
  norm_num
  ring

end Poly.Layout.Mandate
