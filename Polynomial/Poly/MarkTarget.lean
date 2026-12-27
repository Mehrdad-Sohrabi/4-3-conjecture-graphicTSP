import Poly.MarkAmount

/-! # A certificate for one direct local estimate

A single source and sink with a valid local charge suffice as a
comparison. The machine tries all admissible choices and takes a least
bill, so the comparison need not identify its actual poles. -/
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

structure Order (a b A B : E → Fin n) (S : Finset (Fin n)) (u t : Fin n) : Prop where
  flip : Flip a b A B S
  last : exits A t = ports a b S t
  next : ∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, B e ∈ S
  prev : ∀ v ∈ S, v ≠ t → v ≠ u → ∃ e ∈ Missing.inner A B S v, B e = v

def Target (a b : E → Fin n) (S : Finset (Fin n)) (q : Bool) (c : ℝ) :=
  ∃ u ∈ S, ∃ t ∈ S, u ≠ t ∧ (q = true ∨ ports a b S t ≠ ∅) ∧
    ∀ (A B : E → Fin n), Order a b A B S u t →
      ∀ P, (∀ v ∈ S, Best a b v (exits A v) (P v)) → 2 * (bill S A P : ℝ) ≤ c

def Emits (D : Tape a b G) (S : Finset (Fin n)) (s w : List ℕ) (q : Bool)
    (P : Fin n → Finset E) :=
  ∀ v ∈ S, D.Lists (choose G v.val (outgoingAt (instanceFor G s w q) v.val)) (P v)

def Certified (M : SimpleGraph (Fin n)) (a b : E → Fin n) (S : Finset (Fin n))
    (rank : Fin n → ℕ) (q : Bool) (c : ℝ) (P : Fin n → Finset E) :=
  (∀ v ∈ S, (P v).Nonempty →
    (P v).card = 2 ∧ P v ⊆ inc a b v ∧ Safe a b v (fun e => decide (e ∈ P v))) ∧
  ∃ t ∈ S, Rule M a b S (if q then {t} else ∅) rank c P

namespace Tape
variable (D : Tape a b G)
include D

theorem comparison (h : Fits a b S rank s w) (hn : Separation.Nonseparable (induced a b S))
    (ht : Target a b S q c) :
    let p := instanceFor G s w q
    least p ∈ poles p ∧ 2 * (total p (least p) : ℝ) ≤ c := by
  let p := instanceFor G s w q
  obtain ⟨u,hu,t,ht,hne,hok,hbill⟩ := ht
  obtain ⟨A,B,hf,hd,hl,hx,hy⟩ := D.oriented h.names hn hu ht hne
  have hz : (u.val,t.val) ∈ poles p := by
    refine in_poles.mpr ⟨h.names.mem.mpr hu,h.names.mem.mpr ht,Fin.val_injective.ne hne,?_⟩
    change q = true ∨ exitsAt (instanceFor G s w q) (u.val,t.val) t.val ≠ []
    rw [ne_eq,D.empty_iff (D.exits_read (q:=q) (z:=(u.val,t.val)) h hf hd ht),hl]
    exact hok
  obtain ⟨P,hp,hb⟩ := D.available (q:=q) (z:=(u.val,t.val)) h hf hd
  obtain ⟨hh,hle⟩ := least_spec hz
  refine ⟨hh,le_trans (b:=2 * (total p (u.val,t.val) : ℝ)) (by gcongr) ?_⟩
  rw [D.total_eq (q:=q) (z:=(u.val,t.val)) h hf hd hp]
  exact hbill _ _ ⟨hf,hl,hx,hy⟩ P hb

omit [DecidableEq E] D in
theorem inc_sub (hf : Flip a b A B S) (v : Fin n) : exits A v ⊆ inc a b v := by
  intro e he
  have ha : A e = v := (mem_filter.mp he).2
  specialize hf e
  exact mem_filter.mpr ⟨mem_univ _,by grind⟩

theorem priced (h : Fits a b S rank s w) (hf : Flip a b A B S)
    (hd : ∀ e, A e ∈ S → B e ∈ S →
      number G s (least (instanceFor G s w q)) (B e).val <
      number G s (least (instanceFor G s w q)) (A e).val)
    (hh : ∀ e, M.Adj (a e) (b e)) (ht : t ∈ S)
    (he : ∀ v ∈ S, v ∉ (if q then {t} else ∅ : Finset (Fin n)) → exits A v ≠ ∅)
    (hp : Emits D S s w q P)
    (hc : 2 * (total (instanceFor G s w q) (least (instanceFor G s w q)) : ℝ) ≤ c) :
    Certified M a b S rank q c P := by
  have hb (v) (hv : v ∈ S) : Best a b v (exits A v) (P v) :=
    D.selected (D.exits_read h hf hd hv) (hp v hv)
  constructor
  · intro v hv hne
    obtain ⟨hc,hs,hb⟩ := (hb v hv).sound hne
    exact ⟨hc,hs.trans (inc_sub hf v),hb⟩
  refine ⟨t,ht,?_⟩
  rw [D.total_eq (q:=q) (z:=least (instanceFor G s w q)) h hf hd hp] at hc
  intro I inst p C
  exact Outer.Direct.Rule.mono (fixed hh h.down hf (fun i => number G s (least (instanceFor G s w q)) i.val)
    hd he hb) hc p C

theorem local_rule (h : Fits a b S rank s w) (hh : ∀ e, M.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (ht : Target a b S q c) (hp : Emits D S s w q P) :
    Certified M a b S rank q c P := by
  let p := instanceFor G s w q
  obtain ⟨hm,hc⟩ := D.comparison h hn ht
  obtain ⟨hi,hj,hne,hok⟩ := in_poles.mp hm
  obtain ⟨u,hu,hu'⟩ := (h.names _).mp hi
  obtain ⟨t,ht,ht'⟩ := (h.names _).mp hj
  have hut : u ≠ t := fun he => hne (hu'.symm.trans ((congrArg Fin.val he).trans ht'))
  obtain ⟨A,B,hf,hd,hl,hx,_⟩ := D.oriented h.names hn hu ht hut
  have heq : (u.val,t.val) = least p := Prod.ext hu' ht'
  change ∀ e, A e ∈ S → B e ∈ S →
    number G s (u.val,t.val) (B e).val < number G s (u.val,t.val) (A e).val at hd
  rw [heq] at hd
  apply D.priced h hf hd hh ht _ hp hc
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
