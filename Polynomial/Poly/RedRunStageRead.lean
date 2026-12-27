import Poly.RedRunStage
open Poly.Weave

/-! # Correctness of the computed exits -/
namespace Poly.Layout.Mandate.Staged
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}

open Poly.Outer.Direct
variable {S R H : Finset (Fin n)} {P : Fin n → Finset E} {A B : E → Fin n}
    {M : SimpleGraph (Fin n)} {rank : Fin n → ℕ}

variable {w : List ℕ} {q : Bool} {z : Quadruple}
variable (D : Tape a b G)

omit [Fintype E] [DecidableEq E] in
theorem goes_iff (h : Fits a b S rank s w) (hf : Flip a b A B S)
    (hd : ∀ e, A e ∈ S → B e ∈ S →
      weight G s z (B e).val < weight G s z (A e).val)
    (hv : v ∈ S) (he : Touch a b v e i) :
    goes (instanceFor G s w q) z v.val i.val ↔ A e = v := by
  have hn := h.weak e
  have ho := h.down e
  have hz := hf e
  have hh := hd e
  unfold Touch at he
  unfold goes instanceFor
  by_cases hi : i ∈ S
  · simp only [List.contains_iff_mem,h.names.mem,hi,ite_true,decide_eq_true_eq]
    grind
  simp only [List.contains_iff_mem,h.names.mem,hi,ite_false,h.levels,decide_eq_true_eq]
  grind

omit [DecidableEq E] in
theorem exits_read (h : Fits a b S rank s w) (hf : Flip a b A B S)
    (hd : ∀ e, A e ∈ S → B e ∈ S →
      weight G s z (B e).val < weight G s z (A e).val)
    (hv : v ∈ S) :
    D.Lists (exitsAt (instanceFor G s w q) z v.val) (exits A v) := by
  intro j
  simp only [exitsAt,instanceFor,List.mem_filter,D.positions,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨e,rfl⟩,he,hgo⟩
    obtain ⟨i,hi,hj⟩ := D.at_site he
    rw [hi] at hgo
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,(goes_iff h hf hd hv hj).mp hgo⟩,rfl⟩
  rintro ⟨e,he,rfl⟩
  have ha : A e = v := (mem_filter.mp he).2
  have ht : Touch a b v e (B e) := by specialize hf e;unfold Touch;grind
  obtain ⟨ht',he'⟩ := D.contact.mpr ht
  refine ⟨⟨e,rfl⟩,ht',?_⟩
  rw [he']
  exact (goes_iff h hf hd hv ht).mpr ha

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
      weight G s z (B e).val < weight G s z (A e).val)
    (hp : ∀ v ∈ S, D.Lists (choose G v.val (exitsAt (instanceFor G s w q) z v.val)) (P v)) :
    total (instanceFor G s w q) z = bill S A P := by
  have hs : s.toFinset = S.image Fin.val := by ext i; rw [List.mem_toFinset,mem_image];exact h.names i
  rw [total,←List.sum_toFinset _ h.unique,hs,sum_image (Fin.val_injective.injOn)]
  exact sum_congr rfl fun v hv => amount_eq D (exits_read D h hf hd hv) (hp v hv)

theorem available (h : Fits a b S rank s w) (hf : Flip a b A B S)
    (hd : ∀ e, A e ∈ S → B e ∈ S →
      weight G s z (B e).val < weight G s z (A e).val) :
    ∃ P : Fin n → Finset E,
      (∀ v ∈ S, D.Lists (choose G v.val (exitsAt (instanceFor G s w q) z v.val)) (P v)) ∧
      ∀ v ∈ S, Best a b v (exits A v) (P v) := by
  have hp (v : Fin n) : ∃ T : Finset E, v ∈ S →
      D.Lists (choose G v.val (exitsAt (instanceFor G s w q) z v.val)) T ∧ Best a b v (exits A v) T := by
    by_cases hv : v ∈ S
    · obtain ⟨T,ht⟩ := D.picks (exits_read D (q:=q) h hf hd hv) v
      exact ⟨T,fun _ => ht⟩
    exact ⟨∅,fun h => (hv h).elim⟩
  choose P hp using hp
  exact ⟨P,fun v hv => (hp v hv).1,fun v hv => (hp v hv).2⟩

end Poly.Layout.Mandate.Staged
