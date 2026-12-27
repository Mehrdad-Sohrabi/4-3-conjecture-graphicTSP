import Poly.LayoutEngine

/-! # Minimal link selection directly from endpoint tables and pairs of shores -/
namespace Poly.Layout.Ballot
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Cut := List ℕ × List ℕ
abbrev EC := encPair EL EL
abbrev Request := Table × List Cut
abbrev EQ := encPair ET (encList EC)

def rule (l : Table) (a : Cut) : Rule :=
  ((l.filter fun z => a.1.contains z.2.1 && a.2.contains z.2.2).map Prod.fst,
   (l.filter fun z => a.1.contains z.2.2 && a.2.contains z.2.1).map Prod.fst)

def roster (p : Request) : Roster := (p.2.map (rule p.1),p.1.map Prod.fst)
def elect (p : Request) := vote (roster p)

@[fun_prop] theorem rule_time {α : Type} {e : α ↪ List Bool} {a : α → Cut} {l : α → Table}
    (hl : ComputableInPolyTime l e ET) (ha : ComputableInPolyTime a e EC) :
    ComputableInPolyTime (fun x => rule (l x) (a x)) e ERu := by
  unfold rule ERu EE
  fun_prop

theorem roster_time : ComputableInPolyTime roster EQ ES := by
  unfold roster EQ ES
  fun_prop

theorem elect_time : ComputableInPolyTime elect EQ EO := vote_time.comp roster_time

theorem elect_machine : RunsInPolyTime EQ EO elect :=
  runsInPolyTime_of_computableInPolyTime elect_time

variable {V E R : Type} {T : Tests V E R} {L : Ends V E}
    {J : E → Link} {I : V → ℕ} {p : Request}

def Represents (I : V → ℕ) (T : Tests V E R) (L : Ends V E) (r : R) (a : Cut) :=
  ∀ e u v, L.joins e u v →
    (I u ∈ a.1 ∧ I v ∈ a.2 ↔ u ∈ T.lower r ∧ T.out r e v)

theorem fits_of_cuts (hi : Function.Injective (fun e => (J e).1))
    (hs : ∀ z, z ∈ p.1 ↔ ∃ e, J e = z)
    (hj : ∀ e, (J e).2 = (I (L.a e),I (L.b e)))
    (hc : ∀ r, ∃ a ∈ p.2, Represents I T L r a)
    (hh : ∀ a ∈ p.2, ∃ r, Represents I T L r a) :
    Fits (fun e => (J e).1) T L (roster p) := by
  have hm (e : E) (test : Link → Bool) :
      (J e).1 ∈ (p.1.filter test).map Prod.fst ↔ test (J e) := by
    simp only [List.mem_map,List.mem_filter,hs]
    constructor
    · rintro ⟨_,⟨⟨f,rfl⟩,hf⟩,he⟩
      exact hi he ▸ hf
    exact fun h => ⟨_,⟨⟨e,rfl⟩,h⟩,rfl⟩
  have good (a : Cut) (r : R) (hr : Represents I T L r a) :
      Matches (fun e => (J e).1) T L r (rule p.1 a) := by
    intro e
    simp only [rule,hm,Bool.and_eq_true,List.contains_iff_mem,hj]
    exact ⟨hr _ _ _ (.inl ⟨rfl,rfl⟩),hr _ _ _ (.inr ⟨rfl,rfl⟩)⟩
  refine ⟨hi,?_,?_,?_⟩
  · intro i
    simp only [roster,List.mem_map,hs]
    constructor
    · rintro ⟨_,⟨e,rfl⟩,he⟩
      exact ⟨_,he⟩
    rintro ⟨e,rfl⟩
    exact ⟨_,⟨e,rfl⟩,rfl⟩
  · intro r
    obtain ⟨a,ha,hr⟩ := hc r
    exact ⟨_,List.mem_map.mpr ⟨_,ha,rfl⟩,good a r hr⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨r,hr⟩ := hh _ ha
  exact ⟨r,good a r hr⟩

theorem guard_cut {K : Type} (B : Links.Tree V) (s : V → K) (base : R → V)
    (kind : R → Kind K) (r : R) (a : Cut)
    (hin : ∀ x, I x ∈ a.1 ↔ x ∈ B.shore s (base r) (kind r))
    (hout : ∀ y, I y ∈ a.2 ↔ y ∉ B.shore s (base r) (kind r) ∧
      (kind r = .leaf ∨ y ≠ base r)) :
    Represents I (B.tests s (B.mark s L) base kind) L r a := by
  intro e u v he
  rw [hin,hout]
  refine and_congr_right fun hu => ?_
  refine and_congr_right fun _ => ?_
  change _ ↔ Links.Tree.allowed (B.mark s L) (base r) (kind r) e v
  cases hk : kind r with
  | leaf => simp [Links.Tree.allowed]
  | internal => simp [Links.Tree.allowed]
  | site c =>
    rw [hk] at hu
    simp only [Links.Tree.allowed,reduceCtorEq,false_or]
    constructor
    · exact fun hv he => (hv he).elim
    intro h hv
    subst v
    exact h rfl (Links.Tree.marked he hu)

end Poly.Layout.Ballot
