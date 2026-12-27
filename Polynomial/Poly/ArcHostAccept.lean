import Poly.ArcHostCarry

/-! # The registered pair only needs its own two edge masks -/
namespace Poly.ArcHost
open Poly.Unlock Poly.Unlock.Register
open GraphicTSP Poly.Trim Poly.Block Poly.Weave Poly.Coupling.Physical Poly.Unlock.Seam
open Gap Finset
open scoped Classical

variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Common} {u : Station} {base : Fin n} {level : Fin n → ℕ}
    {s t : ↥S} {A : Rows} (z : Inside G S u.1.1)

lemma accept (hz : Permitted G S base level p u) (hf : Full z M)
    (hne : s ≠ t)
    {B : Trim.Pair} (hb : Table (numbering z) (Blocks.part M S) s t B)
    (hclosed : encodeRow u.1.1 B.1 ∈ tables u) (hopen : encodeRow u.1.1 B.2 ∈ tables u)
    (b : Bool) (hp : ∀ v ∈ S, Even (terminals b s.val.val t.val.val v.val + exitsAt p.2.2 v.val)) :
    Eligible G base level p S (offer n p u) (3 * (Register.charge z B b + (pay p u).length)) := by
  obtain ⟨hc,ho,_⟩ := hb
  cases b with
  | false =>
    apply usable hz (m:=back (numbering z) B.1) (w:=encodeRow u.1.1 B.1)
      (restored z hf hc.symm hc.supp) hclosed _ hc.conn
    intro x
    apply (hc.even x).add
    simpa [terminals,Coupling.Multi.deficit] using hp x.val x.property
  | true =>
    apply usable hz (m:=back (numbering z) B.2) (w:=encodeRow u.1.1 B.2)
      (restored z hf ho.symm ho.supp) hopen _ ho.conn
    intro x
    apply Nat.even_add.mpr
    refine Iff.trans ?_ (Nat.even_add.mp (hp _ x.property))
    rw [← Nat.not_odd_iff_even,← Nat.not_odd_iff_even,ho.odd]
    apply not_congr
    simp only [terminals,Coupling.Multi.deficit,ite_true,Fin.val_inj,Subtype.val_inj]
    by_cases h₁ : s = x
    · subst x;simp [hne.symm]
    by_cases h₂ : t = x
    · subst x;simp [hne]
    simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]

variable {I : Type} [Fintype I] {weight : I → ℝ} {r : I → Common}

theorem pair_earns (hz : ∀ i, Permitted G S base level (r i) u) (hf : Full z G)
    (hne : s ≠ t)
    {B : Trim.Pair} (hb : Table (numbering z) (Blocks.part G S) s t B)
    (hclosed : encodeRow u.1.1 B.1 ∈ tables u) (hopen : encodeRow u.1.1 B.2 ∈ tables u)
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (hm : (∑ i, if state i then weight i else 0) = 2 / 3)
    (hp : ∀ i, ∀ v ∈ S, Even (terminals (state i) s.val.val t.val.val v.val + exitsAt (r i).2.2 v.val))
    {b : ℝ} (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base level r weight u (4 * (S.card : ℝ) - 6 + b) := by
  refine ⟨fun i => 3 * (Register.charge z B (state i) + (pay (r i) u).length),
    fun i => accept z (hz i) hf hne hb hclosed hopen (state i) (hp i),?_⟩
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (Register.price z hb hw state hm) he

end Poly.ArcHost
