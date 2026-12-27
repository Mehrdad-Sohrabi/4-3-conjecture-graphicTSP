import Poly.LayoutElection

/-! # From computed orientation bits to the exact choice used in the tree proof -/
namespace Poly.Layout.Ballot
open Trim Gap Gap.Links Finset
open scoped Classical
variable {V E R : Type} {T : Tests V E R} {L : Ends V E} {I : E → Pair} {p : Roster}

def tail (L : Ends V E) (e : E) (b : Bool) := if b then L.a e else L.b e
def head (L : Ends V E) (e : E) (b : Bool) := if b then L.b e else L.a e

theorem Fits.chosen [Fintype E] (h : Fits I T L p) (hall : ∀ r, ∃ e, T.covers L r e) :
    ∃ C : Choice T L, (∀ e, e ∈ C.chosen ↔ I e ∈ winners p) ∧
      (∀ e : ↥C.chosen, C.tail e = tail L e.val (forwards p (I e.val)) ∧
       C.head e = head L e.val (forwards p (I e.val))) ∧
      ∀ q, q ∈ vote p ↔ ∃ e : ↥C.chosen, (I e.val,forwards p (I e.val)) = q := by
  have h₀ : meets p.1 p.2 := by
    apply meets_iff.mpr
    intro a ha
    obtain ⟨r,hr⟩ := h.sound _ ha
    obtain ⟨e,he⟩ := hall r
    exact ⟨_,(h.names _).mpr ⟨e,rfl⟩,(hr.iff e).mpr he⟩
  obtain ⟨hsub,hm,_⟩ := scan p p.2 p.2 h₀
  let S := univ.filter fun e => I e ∈ winners p
  have in_decode {e : E} : e ∈ S ↔ I e ∈ winners p := by simp [S]
  have ok : T.meets L S := by
    intro r
    obtain ⟨a,ha,hr⟩ := h.complete r
    obtain ⟨i,hi,hc⟩ := meets_iff.mp hm a ha
    obtain ⟨e,rfl⟩ := (h.names i).mp (hsub hi)
    exact ⟨e,in_decode.mpr hi,(hr.iff _).mp hc⟩
  let a (e : ↥S) := tail L e.val (forwards p (I e.val))
  let b (e : ↥S) := head L e.val (forwards p (I e.val))
  have privateTest (e : ↥S) : ∃ r, a e ∈ T.lower r ∧ T.out r e.val (b e) ∧
      ∀ f : ↥S, T.covers L r f.val → f = e := by
    obtain ⟨hs,hc,hu⟩ := voted h₀ (in_decode.mp e.property)
    obtain ⟨r,hr⟩ := h.sound _ hs
    have he (f : ↥S) (hf : T.covers L r f.val) : f = e :=
      Subtype.ext (h.inj (hu _ (in_decode.mp f.property) ((hr.iff _).mpr hf)))
    have h₁ : a e ∈ T.lower r ∧ T.out r e.val (b e) := by
      unfold a b tail head
      rw [covers,Bool.or_eq_true] at hc
      by_cases hv : forwards p (I e.val) = true
      · rw [ite_eq_left hv,ite_eq_left hv]
        exact (hr _).1.mp (List.contains_iff_mem.mp hv)
      rw [ite_eq_right hv,ite_eq_right hv]
      exact (hr _).2.mp (List.contains_iff_mem.mp (hc.resolve_left hv))
    exact ⟨r,h₁.1,h₁.2,he⟩
  choose test hi ho he using privateTest
  have mins (U) (hu : U ⊆ S) (hm : T.meets L U) : U = S := by
    apply Subset.antisymm hu
    intro e hev
    obtain ⟨f,hf,hc⟩ := hm (test ⟨e,hev⟩)
    have eq : f = e := congrArg Subtype.val (he _ ⟨f,hu hf⟩ hc)
    exact eq ▸ hf
  have hj (e : ↥S) : L.joins e.val (a e) (b e) := by
    unfold a b tail head
    split
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨rfl,rfl⟩
  refine ⟨⟨S,ok,mins,test,a,b,hj,hi,ho,he⟩,fun _ => in_decode,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro q
  rw [vote,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨e,rfl⟩ := (h.names i).mp (hsub hi)
    exact ⟨⟨e,in_decode.mpr hi⟩,rfl⟩
  rintro ⟨e,rfl⟩
  exact ⟨_,in_decode.mp e.property,rfl⟩

end Poly.Layout.Ballot
