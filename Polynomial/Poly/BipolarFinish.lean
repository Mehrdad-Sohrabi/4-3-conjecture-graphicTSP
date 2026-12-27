import Poly.BipolarExtend
import Poly.BipolarBound
namespace Poly.Pathway
open Poly.Layout Poly.Trim Gap Gap.Links Gap.Separation Finset
variable {V E : Type} [DecidableEq V] {L : Ends V E} {u v w : V} {A : Finset E} {e : E}
variable [Fintype V] [Fintype E] [DecidableEq E]
    {p : Input} {I : V → ℕ} {J : E → Link} {l : Table} {d : E}

namespace Model
variable (m : Model I J L e p)
include m


theorem scan (hl : l ⊆ p.2) (ho : e ∉ setOfLinks J l)
    (q : Interval L (rate p I) (setOfLinks J l) u v)
    (xs : Table) (hn : Fintype.card E ≤ (setOfLinks J l).card + xs.length) :
    let R := setOfLinks J (xs.foldl (advance p) l)
    e ∉ R ∧ setOfLinks J l ⊆ R ∧ Path L R (L.a e) (L.b e) := by
  induction xs generalizing l u v with
  | nil =>
    have hs := card_lt_univ_of_notMem ho
    simp at hn
    omega
  | cons z xs ih =>
    cases h : cand p l with
    | nil =>
      dsimp only
      rw [m.done hl h]
      obtain ⟨rfl,rfl⟩ := m.endpoint_max q (fun d hd => by
        have := (m.passes hl d).mpr hd
        simp [h] at this)
      exact ⟨ho,Subset.rfl,q.path⟩
    | cons a ys =>
      have ha : a ∈ cand p l := by simp [h]
      obtain ⟨d,rfl⟩ := (m.keys a).mp (List.mem_filter.mp ha).1
      obtain ⟨hd,hn',i,j,hq⟩ := m.extend_one q ((m.passes hl d).mp ha)
      have he : setOfLinks J (advance p l z) = insert d (setOfLinks J l) := by
        ext b
        simp only [key,advance,List.mem_filter,m.link_in,true_and,h,List.isEmpty_cons,Bool.not_false,List.headD_cons,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,m.inj.eq_iff,List.contains_iff_mem,mem_insert]
        grind
      rw [← he] at hq
      have hu : Fintype.card E ≤ (setOfLinks J (advance p l z)).card + xs.length := by
        rw [he,card_insert_of_notMem hn']
        rw [List.length_cons] at hn
        omega
      obtain ⟨h₁,h₂,h₃⟩ := ih (l:=advance p l z) List.filter_sublist.subset
        (by rw [he];simp [ho,hd.symm]) hq hu
      rw [he] at h₂
      exact ⟨h₁,Subset.trans (subset_insert _ _) h₂,h₃⟩

theorem through (ho : e ∉ setOfLinks J l)
    (q : ∃ u v, Interval L (rate p I) (setOfLinks J l) u v) :
    let R := setOfLinks J (extend p l)
    e ∉ R ∧ setOfLinks J l ⊆ R ∧ Path L R (L.a e) (L.b e) := by
  have he : setOfLinks J (start p l) = setOfLinks J l := by
    ext d
    simp [start,m.link_in]
  have hi : Function.Injective
      (fun d : E => (⟨J d,List.mem_toFinset.mpr (m.link_in d)⟩ : ↥p.2.toFinset)) :=
    fun _ _ hh => m.inj (congrArg Subtype.val hh)
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at hc
  have hn := hc.trans (List.toFinset_card_le _)
  obtain ⟨u,v,hq⟩ := q
  rw [← he] at ho hq
  have h := m.scan (l:=start p l) List.filter_sublist.subset ho hq p.2
    (hn.trans (Nat.le_add_left _ _))
  dsimp only at h
  rw [he] at h
  exact h

theorem single (hl : L.a d ≠ L.b d) (hd : d ≠ e) :
    let R := setOfLinks J (extend p [J d])
    e ∉ R ∧ d ∈ R ∧ Path L R (L.a e) (L.b e) := by
  have he : setOfLinks J [J d] = {d} := by ext; simp [m.inj.eq_iff]
  have hi : Function.Injective (rate p I) := m.fit.inj
  have ht : ∃ i j, Interval L (rate p I) (setOfLinks J [J d]) i j := by
    rw [he]
    rcases lt_or_gt_of_ne (hi.ne hl) with h|h
    · exact ⟨_,_,beginInterval (Or.inr ⟨rfl,rfl⟩) h⟩
    exact ⟨_,_,beginInterval (Or.inl ⟨rfl,rfl⟩) h⟩
  obtain ⟨h₁,h₂,h₃⟩ := m.through (by rw [he];simp [hd.symm]) ht
  exact ⟨h₁,h₂ (by simp),h₃⟩

end Model
end Poly.Pathway
