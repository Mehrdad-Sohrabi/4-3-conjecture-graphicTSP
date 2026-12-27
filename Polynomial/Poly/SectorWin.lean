import Poly.SectorBase
import Poly.PatchedCore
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

def Won (G : SimpleGraph (Fin n)) (a b : E → Fin n) (S R : Finset (Fin n)) (rank : Fin n → ℕ)
    (p : I → ℝ) (C : I → E → Bool) (x : I → List Bool) (L : List Sheet) (c : ℝ) :=
  ∃ M : I → Piece (Fin n), (∀ i, Local G a b S R rank (C i) (M i)) ∧
    (∀ i u v, let N := charged a b S (C i)
      Even (M i u v + N u v + delta L (x i) N u v)) ∧
    ∑ i, p i * (3 * Gap.length (M i)) ≤ c

def Win (G : SimpleGraph (Fin n)) (A B : E → Fin n) (S R : Finset (Fin n)) (f rank : Fin n → ℕ)
    (P : Fin n → Finset E) (p : I → ℝ) (C : I → E → Bool) (x : I → List Bool) (s : Sheet) :=
  ∃ Z ⊆ S, (∀ v : Fin n, v.val ∈ s.1.1 ↔ v ∈ Z) ∧
    Sector G A B S R Z f rank p C
      (fun i => increment s (x i) (charged A B S (C i))) (2 * (bill Z A P : ℝ) - 2)

def SplitList (L : List Sheet) :=
  L = [] ∨ (∃ u, L = [u]) ∨ ∃ u v, L = [u,v] ∧ ∀ a ∈ u.1.1, a ∉ v.1.1

theorem Won.flip (hf : Flip a b A B S)
    (hw : Won G A B S R rank p C x L c) : Won G a b S R rank p C x L c := by
  have hi (v : Fin n) : inc A B v = inc a b v := by
    ext e
    simp only [inc,mem_filter,mem_univ,true_and]
    specialize hf e
    grind
  have hs (e : E) : A e ∈ S ↔ a e ∈ S := by specialize hf e; grind
  obtain ⟨M,hM,hp,hh⟩ := hw
  refine ⟨M,fun i => ⟨(hM i).symm,(hM i).host,
    fun v => by simpa only [Accounts.bill,hi,hs] using (hM i).parity v,(hM i).escape⟩,?_,hh⟩

  intro i
  have he : charged a b S (C i) = charged A B S (C i) := by
    funext u v
    unfold charged
    apply congrArg Finset.card
    ext e
    specialize hf e
    simp only [mem_filter,mem_univ,true_and]
    grind
  rw [he]
  exact hp i

theorem sector_won (h : Sector G A B S R S f rank p C
    (fun i => delta L (x i) (charged A B S (C i))) d) (hc : d ≤ c) :
    Won G A B S R rank p C x L c := by
  obtain ⟨M,hs,hh,hp,he,hr,ht⟩ := h
  refine ⟨M,fun i => ⟨hs i,hh i,hp i,?_⟩,hr,ht.trans hc⟩
  intro T ht hn hd
  obtain ⟨v,hv,hl⟩ := exists_min_image T f hn
  exact he i T ht hd v hv (ht hv) hl

end Poly.Layout.Mandate
