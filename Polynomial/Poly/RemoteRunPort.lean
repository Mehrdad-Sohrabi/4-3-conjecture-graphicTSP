import Poly.RemoteRunDefs

/-! # Locating both physical exits from the original tape -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

theorem at_site (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k)
    (hv : v ∈ fiber k) (i : ℕ) :
    i ∈ row (dropTable (job d C r) w) v.val ↔
    ∃ e ∈ X.outs k, X.a e = v ∧ ((encoding h hw).idx e).val = i := by
  rw [show row (dropTable (job d C r) w) v.val =
      row (ramps (graph (graphInput G,d) w.1) (physicalRanks d w)) v.val from rfl,
    lists_drops h hw v i]
  constructor
  · rintro ⟨e,he,hi⟩
    obtain ⟨ha,hl⟩ := (mem_filter.mp he).2
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hv,?_⟩,ha,hi⟩
    intro hb
    exact hl.ne (X.level_eq k hb hv)
  rintro ⟨e,he,rfl,hi⟩
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,ho e hv (mem_filter.mp he).2.2⟩,hi⟩

theorem site_exact (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k)
    (l : X.Pivot k) (u : ℕ) :
    u ∈ sites d (dropTable (job d C r) w) (name d C k) ↔
    u = (X.a l.e).val ∨ u = (X.a l.d).val := by
  obtain ⟨hc,hf⟩ := cell h k
  rw [sites,List.mem_filter,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨hu,hn⟩
    let v : Fin n := ⟨u,hc.2 _ hu⟩
    have hv : v ∈ fiber k := hf ▸ mem_elems.mpr hu
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨e,he,ha,_⟩ := (at_site (r:=r) h hw ho hv i).mp hi
    change v.val = _ ∨ v.val = _
    rw [← ha]
    rw [l.eq,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl <;> simp
  have aux (e : X.Wire) (he : e ∈ X.outs k) :
      (X.a e).val ∈ row (fibers d) (name d C k) ∧
        row (dropTable (job d C r) w) (X.a e).val ≠ [] := by
    have hv := (mem_filter.mp he).2.1
    exact ⟨mem_elems.mp (hf.symm ▸ hv),List.ne_nil_of_mem
      ((at_site (r:=r) h hw ho hv _).mpr ⟨e,he,rfl,rfl⟩)⟩
  rintro (rfl|rfl)
  · exact aux _ l.first
  exact aux _ l.last

theorem slot_eq (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k)
    (l : X.Pivot k) (e : X.Wire) (he : e ∈ X.outs k) :
    slot (dropTable (job d C r) w) (X.a e).val = ((encoding h hw).idx e).val := by
  have ht := at_site (r:=r) h hw ho (mem_filter.mp he).2.1
  have hh := head_witness 0 ⟨_,(ht _).mpr ⟨e,he,rfl,rfl⟩⟩
  obtain ⟨f,hf,ha,hi⟩ := (ht _).mp hh
  have heq : f = e := by
    rw [l.eq,mem_insert,mem_singleton] at he hf
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> first
      | rfl
      | exact (l.ne ha).elim
      | exact (l.ne ha.symm).elim
  subst f
  exact hi.symm

def flip (l : X.Pivot k) : X.Pivot k where
  e := l.d
  d := l.e
  eq := l.eq.trans (pair_comm _ _)
  ne := l.ne.symm
  through := l.through
  two := l.two
  inactive v hv ha hb := l.inactive v hv hb ha

end Poly.Layout.Physical.Remote
