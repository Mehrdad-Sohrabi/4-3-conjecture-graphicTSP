import Poly.LayoutBallot
import Poly.LayoutSpokes

/-! # Correctness of the polynomial minimal-cover scan -/
namespace Poly.Layout.Ballot
open Trim Gap Gap.Links Finset

variable {p : Roster} {s t : List Pair} {i : Pair} {bs : List Rule}

theorem meets_iff : meets bs s ↔ ∀ a ∈ bs, ∃ j ∈ s, covers a j := by
  simp [meets]

theorem erase_iff {j : Pair} : j ∈ erase s i ↔ j ∈ s ∧ j ≠ i := by simp [erase]

theorem more (hs : s ⊆ t) (hm : meets bs s) : meets bs t := by
  apply meets_iff.mpr
  intro a ha
  obtain ⟨j,hj,hc⟩ := meets_iff.mp hm a ha
  exact ⟨j,hs hj,hc⟩

theorem scan (p : Roster) (l s : List Pair) (hm : meets p.1 s) :
    let q := l.foldl (take p) s
    q ⊆ s ∧ meets p.1 q ∧ ∀ i ∈ l, i ∈ q → ¬meets p.1 (erase q i) := by
  induction l generalizing s with
  | nil => exact ⟨List.Subset.refl _,hm,by simp⟩
  | cons i l ih =>
    have hv : meets p.1 (take p s i) := by
      unfold take
      split
      · assumption
      exact hm
    obtain ⟨hq,hh,hk⟩ := ih _ hv
    have hsub := List.Subset.trans hq (shrink _ _ _).subset
    refine ⟨hsub,hh,?_⟩
    intro j hj hmem
    rcases List.mem_cons.mp hj with rfl|hj
    · intro h'
      have he : meets p.1 (erase s j) :=
        more (fun _ hu => erase_iff.mpr ⟨hsub (erase_iff.mp hu).1,(erase_iff.mp hu).2⟩) h'
      have hj' := hq hmem
      rw [take,ite_eq_left he,erase_iff] at hj'
      exact hj'.2 rfl
    exact hk _ hj hmem

theorem voted (hm : meets p.1 p.2) (hi : i ∈ winners p) :
    let a := (critical p i).headD ([],[])
    a ∈ p.1 ∧ covers a i ∧ ∀ j ∈ winners p, covers a j → j = i := by
  obtain ⟨hs,hm',hn⟩ := scan p p.2 p.2 hm
  have hno : ¬meets p.1 (erase (winners p) i) := hn i (hs hi) hi
  rw [meets_iff] at hno
  push Not at hno
  obtain ⟨b,hb,he⟩ := hno
  have hh : b ∈ critical p i := by
    refine List.mem_filter.mpr ⟨hb,?_⟩
    simp only [Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
    exact fun ⟨j,hj,h⟩ => he j hj h
  let a := (critical p i).headD ([],[])
  obtain ⟨ha,hn'⟩ := List.mem_filter.mp (head_witness ([],[]) ⟨b,hh⟩)
  have hh' (j) (hj : j ∈ winners p) (hc : covers a j) : j = i := by
    by_contra hne
    have hz : (erase (winners p) i).any (covers a) :=
      List.any_eq_true.mpr ⟨j,erase_iff.mpr ⟨hj,hne⟩,hc⟩
    exact (Bool.not_eq_true _).mpr ((Bool.not_eq_true' _).mp hn') hz
  obtain ⟨j,hj,hc⟩ := meets_iff.mp hm' a ha
  rw [hh' j hj hc] at hc
  exact ⟨ha,hc,hh'⟩

variable {V E R : Type} {T : Tests V E R} {L : Ends V E} {I : E → Pair}

def Matches (I : E → Pair) (T : Tests V E R) (L : Ends V E) (r : R) (a : Rule) :=
  ∀ e, (I e ∈ a.1 ↔ L.a e ∈ T.lower r ∧ T.out r e (L.b e)) ∧
       (I e ∈ a.2 ↔ L.b e ∈ T.lower r ∧ T.out r e (L.a e))

structure Fits (I : E → Pair) (T : Tests V E R) (L : Ends V E) (p : Roster) : Prop where
  inj : Function.Injective I
  names : ∀ i, i ∈ p.2 ↔ ∃ e, I e = i
  complete : ∀ r, ∃ a ∈ p.1, Matches I T L r a
  sound : ∀ a ∈ p.1, ∃ r, Matches I T L r a

theorem Matches.iff {a : Rule} {r : R} (h : Matches I T L r a) (e : E) :
    covers a (I e) ↔ T.covers L r e := by
  rw [covers,Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem,(h e).1,(h e).2]
  constructor
  · rintro (hh|hh)
    · exact ⟨_,_,.inl ⟨rfl,rfl⟩,hh⟩
    exact ⟨_,_,.inr ⟨rfl,rfl⟩,hh⟩
  rintro ⟨u,v,⟨rfl,rfl⟩|⟨rfl,rfl⟩,hh⟩
  · exact .inl hh
  exact .inr hh

end Poly.Layout.Ballot
