import Poly.MarkDuties

/-! # Every guard test is generated, and each survivor's orientation is certified. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {V K E : Type} {B : Links.Tree V} {I : V → ℕ} {w : Wood} {a : Rows}
    {s : V → K} {d u v : V}

theorem complete (h : TreeRead I w B) (ha : Siblings I B s a)
    (L : Ends V E) (d : V) (r : Task B s d) :
    ∃ b ∈ cuts w a (I d), Represents I (tests B s d L) L r b := by
  have hd : B.Duties s d (base r) (kind r) := r.property
  by_cases hb : kind r = .leaf ∨ kind r = .internal
  · have hn : base r ≠ B.root := by
      rcases hb with he|he <;> rw [he] at hd <;> exact hd.1
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,(others h _).mpr hn,rfl⟩)),
      trunk h L r hb⟩
  obtain ⟨c,hk⟩ : ∃ c, kind r = .site c := by
    cases he : kind r with
    | leaf => exact (hb (.inl he)).elim
    | internal => exact (hb (.inr he)).elim
    | site c => exact ⟨c,rfl⟩
  rw [hk] at hd
  obtain ⟨v,hv⟩ := hd.1.1
  have hs : kind r = .site (s v) := by rw [hv.2.2,hk]
  have hh : admit w a (I d) (I v) := (admitted h ha hv.apart).mpr (by rw [hv.2.1,hv.2.2]; exact hd)
  exact ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,
    List.mem_filter.mpr ⟨(others h _).mpr hv.apart,hh⟩,rfl⟩)),window h ha L r hv.apart hv.2.1.symm hs⟩

theorem sound (h : TreeRead I w B) (ha : Siblings I B s a)
    (L : Ends V E) (d : V) (b : Cut) (hb : b ∈ cuts w a (I d)) :
    ∃ r : Task B s d, Represents I (tests B s d L) L r b := by
  rcases List.mem_append.mp hb with hl|hl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    obtain ⟨u,rfl⟩ := (h.names _).mp (List.mem_filter.mp hi).1
    have hn := (others h _).mp hi
    by_cases hc : B.hasChild u
    · let r : Task B s d := ⟨(u,.internal),hn,hc⟩
      exact ⟨r,trunk h L r (.inr rfl)⟩
    let r : Task B s d := ⟨(u,.leaf),hn,hc⟩
    exact ⟨r,trunk h L r (.inl rfl)⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hi,hj⟩ := List.mem_filter.mp hi
  obtain ⟨v,rfl⟩ := (h.names _).mp (List.mem_filter.mp hi).1
  have hn := (others h _).mp hi
  let r : Task B s d := ⟨(B.parent v,.site (s v)),(admitted h ha hn).mp hj⟩
  exact ⟨r,window h ha L r hn rfl rfl⟩

def Exact {R : Type} {T : Tests V E R} {L : Ends V E}
    (key : E → Pair) (C : Choice T L) (l : List (Pair × Bool)) : Prop :=
  ∀ i b, (i,b) ∈ l ↔ ∃ e : ↥C.chosen, key e.val = i ∧ C.tail e = tail L e.val b ∧
    C.head e = head L e.val b

theorem orient [Fintype E] {L : Ends V E} {J : E → Link} {l : Table}
    (h : TreeRead I w B) (ha : Siblings I B s a) (d : V)
    (hi : Function.Injective (fun e => (J e).1))
    (hs : ∀ z, z ∈ l ↔ ∃ e, J e = z)
    (hj : ∀ e, (J e).2 = (I (L.a e),I (L.b e)))
    (hc : ∀ r, ∃ e, (tests B s d L).covers L r e) :
    ∃ C : Choice (tests B s d L) L, Exact (fun e => (J e).1) C (directed w a (I d) l) := by
  let p := roster (l,cuts w a (I d))
  have fit : Fits (fun e => (J e).1) (tests B s d L) L p :=
    fits_of_cuts (p:=(l,cuts w a (I d))) hi hs hj (complete h ha L d) (sound h ha L d)
  obtain ⟨C,_,ht,hv⟩ := fit.chosen hc
  refine ⟨C,?_⟩
  intro i b
  change (i,b) ∈ vote p ↔ _
  rw [hv]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨e,rfl,ht e⟩
  rintro ⟨e,rfl,ht',hh'⟩
  have hne : C.tail e ≠ C.head e := by
    intro he
    have hu := C.inside e
    rw [he] at hu
    exact (C.outside e).1 hu
  have he : forwards p (J e.val).1 = b := by
    obtain ⟨h₁,h₂⟩ := ht e
    by_contra hno
    apply hne
    refine ht'.trans (Eq.trans ?_ h₂.symm)
    cases h₃ : forwards p (J e.val).1 <;> cases b <;> first | rfl | exact (hno h₃).elim
  exact ⟨e,Prod.ext rfl he⟩

end Poly.Layout.Mark
