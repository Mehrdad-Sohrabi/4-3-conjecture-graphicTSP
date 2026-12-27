import Poly.UnlockPortal
import Poly.UnlockService

/-! # The strict price in the simultaneous exterior evaluation -/
namespace Poly.Unlock.Register
open GraphicTSP Poly.Trim Poly.Block Poly.Weave Poly.Coupling.Physical Poly.Unlock.Seam
open Gap Finset
open scoped Classical

variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Common} {u : Station} {base : Fin n} {level : Fin n → ℕ}
    {s t : ↥S} {A : Rows} (z : Inside G S u.1.1)

noncomputable def charge (B : Trim.Pair) (b : Bool) :=
  if b then Gap.length (back (numbering z) B.2) else Gap.length (back (numbering z) B.1)

lemma eligible (hz : Permitted G S base level p u) (hf : Full z M)
    (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val) (hne : s ≠ t)
    {B : Trim.Pair} (hb : Table (numbering z) (Blocks.part M S) s t B)
    (b : Bool) (hp : ∀ v ∈ S, Even (twoNeed u b v.val + exitsAt p.2.2 v.val)) :
    Eligible G base level p S (offer n p (register u B)) (3 * (charge z B b + (pay p u).length)) := by
  have hz' : Permitted G S base level p (register u B) :=
    ⟨hz.room,hz.root,hz.crossing,hz.descends,hz.reserve⟩
  obtain ⟨hc,ho,_⟩ := hb
  cases b with
  | false =>
    apply usable hz' (m:=back (numbering z) B.1) (w:=encodeRow u.1.1 B.1)
      (restored z hf hc.symm hc.supp) _ _ hc.conn
    · simp only [tables,register,List.mem_cons]
      exact .inr (.inr (.inr (.inr (.inr (.inl trivial)))))
    intro x
    apply (hc.even x).add
    simpa [twoNeed,terminals,Coupling.Multi.deficit] using hp x.val x.property
  | true =>
    apply usable hz' (m:=back (numbering z) B.2) (w:=encodeRow u.1.1 B.2)
      (restored z hf ho.symm ho.supp) _ _ ho.conn
    · simp only [tables,register,List.mem_cons]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl trivial))))))
    intro x
    apply Nat.even_add.mpr
    refine Iff.trans ?_ (Nat.even_add.mp (hp _ x.property))
    rw [← Nat.not_odd_iff_even,← Nat.not_odd_iff_even,ho.odd]
    apply not_congr
    simp only [twoNeed,terminals,Coupling.Multi.deficit,hs,ht,ite_true,Fin.val_inj,Subtype.val_inj]
    by_cases h₁ : s = x
    · subst x;simp [hne.symm]
    by_cases h₂ : t = x
    · subst x;simp [hne]
    simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]

variable {I : Type} [Fintype I] {weight : I → ℝ} {r : I → Common}

lemma price {B : Trim.Pair} (hb : Table (numbering z) (Blocks.part M S) s t B)
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (ht : (∑ i, if state i then weight i else 0) = 2 / 3) :
    ∑ i, weight i * (3 * charge z B (state i)) ≤ 4 * (S.card:ℝ) - 6 := by
  have hf : (∑ i, if state i = false then weight i else 0) = 1 / 3 := by
    have ha : (∑ i, if state i = false then weight i else 0) +
        (∑ i, if state i then weight i else 0) = 1 := by
      rw [← sum_add_distrib,← hw]
      exact sum_congr rfl (by intro i _;cases state i <;> simp)
    linarith
  rw [states_mean state weight (fun a => 3 * charge z B a),Fintype.sum_bool,hf,ht]
  have he := hb.2.2
  rw [Fintype.card_coe] at he
  simp [charge]
  linarith

theorem earns (hz : ∀ i, Permitted G S base level (r i) u)
    (hf : Full z M) (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (hne : s ≠ t) (h : Serves (Blocks.part M S) s t)
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (hm : (∑ i, if state i then weight i else 0) = 2 / 3)
    (hp : ∀ i, ∀ v ∈ S, Even (twoNeed u (state i) v.val + exitsAt (r i).2.2 v.val))
    {b : ℝ} (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base level r weight (enrich (A,u)) (4 * (S.card : ℝ) - 6 + b) := by
  obtain ⟨B,hb,hc⟩ := station_machine.2 z hA hs ht h
  rw [hc]
  refine ⟨fun i => 3 * (charge z B (state i) + (pay (r i) u).length),
    fun i => eligible z (hz i) hf hs ht hne hb (state i) (hp i),?_⟩
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (price z hb hw state hm) he

end Poly.Unlock.Register
