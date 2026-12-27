import Poly.SortedValue

/-! # Reading the numerical cost test at the selected poles -/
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

variable {u t : Fin n} {c : ℝ}

def Draft (M : SimpleGraph (Fin n)) (a b : E → Fin n) (S : Finset (Fin n))
    (rank : Fin n → ℕ) (q : Bool) (c : ℝ) (P : Fin n → Finset E) :=
  (∀ v ∈ S, (P v).Nonempty →
    (P v).card = 2 ∧ P v ⊆ inc a b v ∧ Safe a b v (fun e => decide (e ∈ P v))) ∧
  ∃ t ∈ S, ∃ (A B : E → Fin n) (f : Fin n → ℕ),
    Flip a b A B S ∧
    (∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)) ∧
    (∀ v ∈ S, v ∉ (if q then {t} else ∅ : Finset (Fin n)) → exits A v ≠ ∅) ∧
    (∀ v ∈ S, Best a b v (exits A v) (P v)) ∧
    2 * (bill S A P : ℝ) ≤ c ∧ (∀ e, M.Adj (a e) (b e)) ∧ Accounts.Descends a b S rank

namespace Tape
variable (D : Tape a b G)
include D

theorem draft_priced (h : Fits a b S rank s w) (hf : Flip a b A B S)
    (hd : ∀ e, A e ∈ S → B e ∈ S →
      number G s (least (instanceFor G s w q)) (B e).val <
      number G s (least (instanceFor G s w q)) (A e).val)
    (hh : ∀ e, M.Adj (a e) (b e)) (ht : t ∈ S)
    (he : ∀ v ∈ S, v ∉ (if q then {t} else ∅ : Finset (Fin n)) → exits A v ≠ ∅)
    (hp : Emits D S s w q P)
    (hc : 2 * (total (instanceFor G s w q) (least (instanceFor G s w q)) : ℝ) ≤ c) :
    Draft M a b S rank q c P := by
  have hb (v) (hv : v ∈ S) : Best a b v (exits A v) (P v) :=
    D.selected (D.exits_read h hf hd hv) (hp v hv)
  constructor
  · intro v hv hne
    obtain ⟨hc,hs,hb⟩ := (hb v hv).sound hne
    exact ⟨hc,hs.trans (inc_sub hf v),hb⟩
  refine ⟨t,ht,?_⟩
  rw [D.total_eq (q:=q) (z:=least (instanceFor G s w q)) h hf hd hp] at hc
  exact ⟨A,B,fun i => number G s (least (instanceFor G s w q)) i.val,hf,hd,he,hb,hc,hh,h.down⟩

theorem draft_total (h : Fits a b S rank s w) (hh : ∀ e, M.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (hp : Emits D S s w q P)
    (hm : least (instanceFor G s w q) ∈ poles (instanceFor G s w q))
    (hc : 2 * (total (instanceFor G s w q) (least (instanceFor G s w q)) : ℝ) ≤ c) :
    Draft M a b S rank q c P := by
  let p := instanceFor G s w q
  obtain ⟨hi,hj,hne,hok⟩ := in_poles.mp hm
  obtain ⟨u,hu,hu'⟩ := (h.names _).mp hi
  obtain ⟨t,ht,ht'⟩ := (h.names _).mp hj
  have hut : u ≠ t := fun he => hne (hu'.symm.trans ((congrArg Fin.val he).trans ht'))
  obtain ⟨A,B,hf,hd,hl,hx,_⟩ := D.oriented h.names hn hu ht hut
  have heq : (u.val,t.val) = least p := Prod.ext hu' ht'
  change ∀ e, A e ∈ S → B e ∈ S →
    number G s (u.val,t.val) (B e).val < number G s (u.val,t.val) (A e).val at hd
  rw [heq] at hd
  apply D.draft_priced h hf hd hh ht _ hp hc
  intro v hv hm
  by_cases hne' : v = t
  · subst v
    have hq : q ≠ true := by rintro hq; exact hm (by simp [hq])
    have hz : exitsAt p (least p) (least p).2 ≠ [] := hok.resolve_left hq
    rw [←ht'] at hz
    exact mt (D.empty_iff (D.exits_read (q:=q) h hf hd ht)).mpr hz
  obtain ⟨e,he,_⟩ := hx v hv hne'
  exact ne_empty_iff_nonempty.mpr ⟨e,he⟩

end Tape
end Poly.Layout.Mandate
