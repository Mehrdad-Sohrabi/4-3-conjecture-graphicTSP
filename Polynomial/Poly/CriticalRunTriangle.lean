import Poly.CriticalRunSplit

namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)}

open Gap.Adaptive

theorem cubic_triangle {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {p q t : V} (hb : Shore.ConnectedOn H univ 2)
    (hp : (neigh H p).card = 3) (hq : (neigh H q).card = 3)
    (hpq : H.Adj p q) (hpt : H.Adj p t) (hqt : H.Adj q t) :
    Removable H p := by
  refine ⟨q,hpq,?_⟩
  intro S hs hh
  by_contra! hd
  have ht := (retain_one hb hs (by omega) hp hqt.ne hpq hpt).resolve_left hh
  have hh' := retain_one hb (mem_compl.mpr hh)
    (by rw [Shore.flip]; omega) hq hpt.ne hpq.symm hqt
  simp [ht,hs] at hh'

theorem triangle_corner (hr : C.RingMember k) (hc : CubicCorners C k)
    (hi : C.Corner a.val) (ht : (orbit (Member.red C k) a).card ≤ 3) :
    Removable (Contraction.inside k) a := by
  let F := Member.red C k
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (Member.degree a hi)
  have hx : F.Adj a x := mem_neigh.mp (by simp [F,he])
  have hy : F.Adj a y := mem_neigh.mp (by simp [F,he])
  have hx' : C.Corner x.val := ⟨a.val,mem_neigh.mpr hx.symm⟩
  have hs : ({a,x,y} : Finset ↥(fiber k)) = orbit F a := by
    refine eq_of_subset_of_card_le (insert_subset (orbit_mem.mpr .rfl)
      (insert_subset (orbit_mem.mpr hx.reachable) (singleton_subset_iff.mpr
      (orbit_mem.mpr hy.reachable)))) ?_
    rwa [card_eq_three.mpr ⟨_,_,_,hx.ne,hy.ne,hxy,rfl⟩]
  have he' : neigh F x = {a,y} := by
    have hsub : neigh F x ⊆ {a,y} := by
      intro z hz
      have hxz := mem_neigh.mp hz
      have hh : z ∈ orbit F a := orbit_mem.mpr (hx.reachable.trans hxz.reachable)
      simpa [← hs,hxz.ne.symm] using hh
    exact eq_of_subset_of_card_le hsub (by rw [card_pair hy.ne,Member.degree x hx'])
  have hxy' : F.Adj x y := mem_neigh.mp (by simp [he'])
  have hu : 3 ≤ Fintype.card ↥(fiber k) := by
    simpa only [Fintype.card_coe] using three k (nonplain_ring k hr)
  have hh := member_twoConnected C.subcubic k
  exact cubic_triangle (Source.base (hh.connected hu) (hh.bridgeless hu))
    (hc a hi) (hc x hx') (inside_edge.mpr (C.red hx))
    (inside_edge.mpr (C.red hy)) (inside_edge.mpr (C.red hxy'))

end Poly.Layout.Physical
