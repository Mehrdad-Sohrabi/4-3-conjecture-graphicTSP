import Poly.MarkOutside
import Poly.MarkSelection

/-! # Requests for physical exits are legal and locally maximal -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}


def Eligible (a b : E → Fin n) (v : Fin n) (U T : Finset E) :=
  T.card = 2 ∧ T ⊆ U ∧ Safe a b v (fun e => decide (e ∈ T))

structure Best (a b : E → Fin n) (v : Fin n) (U T : Finset E) : Prop where
  sound : T.Nonempty → Eligible a b v U T
  finds : (∃ P, Eligible a b v U P) → T.Nonempty

namespace Tape
variable (D : Tape a b G)
include D

omit [Fintype E] in
theorem safe_iff (hs : D.Lists s U) :
    safe G v.val s ↔ Safe a b v (fun e => decide (e ∈ U)) := by
  simp only [safe,List.any_eq_true,Bool.and_eq_true,D.positions,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_iff_mem]
  constructor
  · rintro ⟨_,⟨e,rfl⟩,⟨he,he'⟩,_,⟨f,rfl⟩,⟨hf,hf'⟩,ho⟩
    obtain ⟨i,hi,hte⟩ := D.at_site he
    obtain ⟨j,hj,htf⟩ := D.at_site hf
    have hne : i ≠ v := by
      have hn := D.ne e
      unfold Touch at hte
      grind
    rw [hi,hj] at ho
    refine ⟨e,f,i,j,decide_eq_true ((D.member hs).mp he'),?_,hte,htf,(D.outside_iff hne).mp ho⟩
    exact decide_eq_false (fun h => by simp [(D.member hs).mpr h] at hf')
  rintro ⟨e,f,i,j,he,hf,hte,htf,ho⟩
  obtain ⟨he',hi⟩ := D.contact.mpr hte
  obtain ⟨hf',hj⟩ := D.contact.mpr htf
  refine ⟨_,⟨e,rfl⟩,⟨he',(D.member hs).mpr (of_decide_eq_true he)⟩,_,⟨f,rfl⟩,⟨hf',?_⟩,?_⟩
  · simp [D.member hs,of_decide_eq_false hf]
  rw [hi,hj]
  apply (D.outside_iff ?_).mpr ho
  have hn := D.ne e
  unfold Touch at hte
  grind

omit [Fintype E] in
theorem picks (hs : D.Lists s U) (v : Fin n) :
    ∃ T : Finset E, D.Lists (choose G v.val s) T ∧ Best a b v U T := by
  by_cases h : choose G v.val s = []
  · refine ⟨∅,by simp [Lists,h],fun hh => (not_nonempty_empty hh).elim,?_⟩
    rintro ⟨P,hP,hsub,hb⟩
    obtain ⟨z,hz,hz'⟩ := D.coded_pair hs hP hsub
    exact (choice_complete hz ((D.safe_iff hz').mpr hb) h).elim
  obtain ⟨hz,hb⟩ := List.mem_filter.mp (choice_valid h)
  obtain ⟨T,hT,hsub,hz⟩ := D.read_pair hs hz
  exact ⟨T,hz,fun _ => ⟨hT,hsub,(D.safe_iff hz).mp hb⟩,
    fun _ => card_pos.mp (by rw [hT];decide)⟩

omit [Fintype E] in
theorem registers {out : Fin n → Finset E} (hr : ∀ v : Fin n, D.Lists (row r v.val) (out v)) :
    ∃ P : Fin n → Finset E, (∀ v, D.Lists (row (requests G r) v.val) (P v)) ∧
      ∀ v, Best a b v (out v) (P v) := by
  choose P hp hb using fun v => D.picks (hr v) v
  refine ⟨P,fun v => ?_,hb⟩
  rw [requests,show G.verts.length = n by simp [D.verts],row_range]
  exact hp _

end Tape

theorem legal {P out : Fin n → Finset E} (ho : ∀ v, out v ⊆ inc a b v)
    (hp : ∀ v, Best a b v (out v) (P v)) : Legal P a b := by
  intro v hv
  obtain ⟨hc,hsub,hs⟩ := (hp v).sound hv
  exact ⟨hc,hsub.trans (ho v),hs⟩

end Poly.Layout.Mandate
