import Poly.SectorSettle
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

theorem start (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (hf : Flip a b A B S) (hd : ∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e))
    (he : ∀ v ∈ S, v ∉ R → exits A v ≠ ∅)
    (hb : ∀ v ∈ S, Best a b v (exits A v) (P v))
    (hw : SiteLaw a b S p C) (hu : Equipped P S p C) : Oriented G a b A B S R f rank P p C := by
  have hi (v : Fin n) : inc A B v = inc a b v := by
    ext e
    simp only [inc,mem_filter,mem_univ,true_and]
    specialize hf e
    grind
  have hs (e : E) : A e ∈ S ↔ a e ∈ S := by specialize hf e; grind
  refine ⟨hf.host hg,?_,hf,hd,he,hb,
    ⟨hw.pos,hw.prob,fun i v => by rw [hi];exact hw.even _ _,
      fun e hv => hw.marginal e ((hs e).mp hv)⟩,hu⟩
  intro e ha hn
  specialize hf e
  specialize ho e
  grind

theorem draft_local {Q : Fin n → Finset E}
    (heq : ∀ v ∈ S, Q v = P v)
    (hb : ∀ v ∈ S, Best a b v (exits A v) (P v)) :
    ∀ v ∈ S, Best a b v (exits A v) (Q v) := by
  intro v hv
  rw [heq v hv]
  exact hb v hv

end Poly.Layout.Mandate
