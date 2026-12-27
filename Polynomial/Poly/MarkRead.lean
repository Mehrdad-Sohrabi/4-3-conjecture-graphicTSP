import Poly.MarkOrientation

/-! # Correctness of the computed exits -/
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
abbrev instanceFor (G : MGraph) (s w : List ℕ) (q : Bool) : Input := ((G,w),s,q)

structure Fits (a b : E → Fin n) (S : Finset (Fin n)) (rank : Fin n → ℕ) (s w : List ℕ) : Prop where
  names : Names s S
  unique : s.Nodup
  down : Accounts.Descends a b S rank
  weak : ∀ e, rank (b e) ≤ rank (a e)
  levels : ∀ v : Fin n, w.getD v.val 0 = rank v


namespace Tape
variable (D : Tape a b G)

omit [Fintype E] [DecidableEq E] in
theorem goes_iff (h : Fits a b S rank s w) (hf : Flip a b A B S)
    (hd : ∀ e, A e ∈ S → B e ∈ S →
      number G s z (B e).val < number G s z (A e).val)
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
      number G s z (B e).val < number G s z (A e).val)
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

omit [Fintype E] [DecidableEq E] in
theorem count (hs : D.Lists s U) (hn : s.Nodup) : s.length = U.card := by
  rw [←List.toFinset_card_of_nodup hn]
  let I : E ↪ ℕ := ⟨D.pos,D.injective⟩
  have he : s.toFinset = U.map I := by ext i;rw [List.mem_toFinset,mem_map];exact hs i
  rw [he,card_map]

end Tape
end Poly.Layout.Mandate
