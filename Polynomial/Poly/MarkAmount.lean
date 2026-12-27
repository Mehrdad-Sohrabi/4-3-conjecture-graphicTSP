import Poly.MarkRead
import Poly.MarkFixed

/-! # Equality of the computed and mathematical bills -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}

open Poly.Outer.Direct
variable {S R H : Finset (Fin n)} {P : Fin n → Finset E} {A B : E → Fin n}
    {M : SimpleGraph (Fin n)} {rank : Fin n → ℕ}

variable {w : List ℕ} {q : Bool} {z : Pair}


namespace Tape

variable (D : Tape a b G)

omit [Fintype E] [DecidableEq E] in
theorem empty_iff (hl : D.Lists s U) : s = [] ↔ U = ∅ := by
  rw [List.eq_nil_iff_forall_not_mem,Finset.eq_empty_iff_forall_notMem]
  constructor
  · exact fun h e he => h _ ((hl _).mpr ⟨e,he,rfl⟩)
  intro h i hi
  obtain ⟨e,he,_⟩ := (hl i).mp hi
  exact h _ he

omit [Fintype E] in
theorem selected (hs : D.Lists s U)
    (hp : D.Lists (choose G v.val s) (P v)) : Best a b v U (P v) := by
  obtain ⟨T,ht,hbest⟩ := D.picks hs v
  have he : T = P v := by
    ext e
    exact (D.member ht).symm.trans (D.member hp)
  exact he ▸ hbest

omit [Fintype E] in
theorem amount_eq (hs : D.Lists (exitsAt (instanceFor G s w q) z v.val) U)
    (hp : D.Lists (choose G v.val (exitsAt (instanceFor G s w q) z v.val)) (P v)) :
    amount (instanceFor G s w q) z v.val = units U (P v) := by
  have hn : (exitsAt (instanceFor G s w q) z v.val).Nodup := List.nodup_range.filter _
  unfold amount units
  dsimp only
  rw [D.count hs hn]
  have h' := D.empty_iff hs
  have h'' := D.empty_iff hp
  have hh (l : List ℕ) : l.isEmpty = true ↔ l = [] := by simp
  simp only [Bool.or_eq_true,Bool.not_eq_true',hh,Bool.eq_false_iff,h',h'',←Finset.ne_empty_iff_nonempty,ne_eq]

theorem total_eq (h : Fits a b S rank s w) (hf : Flip a b A B S)
    (hd : ∀ e, A e ∈ S → B e ∈ S →
      number G s z (B e).val < number G s z (A e).val)
    (hp : ∀ v ∈ S, D.Lists (choose G v.val (exitsAt (instanceFor G s w q) z v.val)) (P v)) :
    total (instanceFor G s w q) z = bill S A P := by
  have hs : s.toFinset = S.image Fin.val := by ext i; rw [List.mem_toFinset,mem_image];exact h.names i
  rw [total,←List.sum_toFinset _ h.unique,hs,sum_image (Fin.val_injective.injOn)]
  exact sum_congr rfl fun v hv => D.amount_eq (D.exits_read h hf hd hv) (hp v hv)

theorem available (h : Fits a b S rank s w) (hf : Flip a b A B S)
    (hd : ∀ e, A e ∈ S → B e ∈ S →
      number G s z (B e).val < number G s z (A e).val) :
    ∃ P : Fin n → Finset E,
      (∀ v ∈ S, D.Lists (choose G v.val (exitsAt (instanceFor G s w q) z v.val)) (P v)) ∧
      ∀ v ∈ S, Best a b v (exits A v) (P v) := by
  have hp (v : Fin n) : ∃ T : Finset E, v ∈ S →
      D.Lists (choose G v.val (exitsAt (instanceFor G s w q) z v.val)) T ∧ Best a b v (exits A v) T := by
    by_cases hv : v ∈ S
    · obtain ⟨T,ht⟩ := D.picks (D.exits_read (q:=q) h hf hd hv) v
      exact ⟨T,fun _ => ht⟩
    exact ⟨∅,fun h => (hv h).elim⟩
  choose P hp using hp
  exact ⟨P,fun v hv => (hp v hv).1,fun v hv => (hp v hv).2⟩

end Tape
end Poly.Layout.Mandate
