import Poly.EarPayFinal

/-! # A removable edge in an inactive ring

All corners of the ring are cubic. A non-removable cubic corner gives a
rich shore. Inside a minimal such shore two adjacent cubic corners cannot
be separated by any two-edge cut, so their common edge is removable.
-/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open Gap.Adaptive Gap.Source
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece}

theorem red_edge (hr : C.RingMember k) (hc : CubicCorners C k) :
    ∃ a b : ↥(fiber k), (Contraction.inside k).Adj a b ∧
      (neigh (Contraction.inside k) a).card = 3 ∧
      (neigh (Contraction.inside k) b).card = 3 ∧
      Removable (Contraction.inside k) a := by
  have hk := nonplain_ring k hr
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    exact three k hk
  have hh := member_twoConnected C.subcubic k
  have hb := Source.base (hh.connected hn) (hh.bridgeless hn)
  obtain ⟨i,hi,hi'⟩ := hr
  let p : ↥(fiber k) := ⟨i,mem_fiber.mpr hi⟩
  have hp := quiet_fork hk hc (hc p hi')
  by_cases he : Removable (Contraction.inside k) p
  · obtain ⟨dp,a,b,_,ha,_,da,_⟩ := hp
    exact ⟨p,a,ha,dp,da,he⟩
  obtain ⟨S,_,hs,_,_,hs',_⟩ := pair_rich hb hp he
  obtain ⟨Z,_,hz,_,a,ha,da⟩ := minimize_rich hb hs' hs
  obtain ⟨_,x,y,hne,hx,hy,dx,dy⟩ := quiet_fork hk hc da
  rcases retain_one hb ha hz.size.le da hne hx hy with hi|hi
  · exact ⟨a,x,hx,da,dx,x,hx,hz.safe ha hi da dx⟩
  exact ⟨a,y,hy,da,dy,y,hy,hz.safe ha hi da dy⟩

theorem red_supplied (hr : C.RingMember k) (hx : ¬C.Exceptional k)
    (hh : X.EffectiveCorners k) (hs : activeVertices X k = ∅) :
    ∃ a b : ↥(fiber k), (Contraction.inside k).Adj a b ∧
      Unlock.Bud.Supplied (Contraction.inside k) a b := by
  have hd (i : ↥(fiber k)) : ¬X.Active k i.val := by
    intro ha
    have hm : i.val ∈ activeVertices X k := mem_filter.mpr ⟨i.property,ha⟩
    simp [hs] at hm
  have hc : CubicCorners C k := fun i hi =>
    (show (neigh (Contraction.inside k) i).card = 2 ∨
      (neigh (Contraction.inside k) i).card = 3 from by
      rw [X.vertex_measure k Subset.rfl i]
      exact X.degree_range k (nonplain_ring k hr) i i.property).resolve_left
        (fun h => hd i (X.active_corners hh i hi h))
  obtain ⟨a,b,h,da,db,he⟩ := red_edge hr hc
  exact ⟨a,b,h,Unlock.Bud.cubic X hr hx hh h.ne da db (fun i _ => hd i) (.inl he)⟩

end Poly.Layout.Physical
