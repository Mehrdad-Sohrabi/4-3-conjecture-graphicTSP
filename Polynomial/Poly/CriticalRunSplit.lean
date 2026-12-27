import Poly.CriticalRunPool

/-! # A minimum size for a blocked interior pair

A two-edge shore with a cubic vertex contains at least three vertices.
A blocked pair therefore excludes pieces on fewer than eight vertices.
-/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)}

theorem rich_three {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} (hb : Shore.ConnectedOn H univ 2) (hs : Adaptive.Rich H S) : 3 ≤ S.card := by
  obtain ⟨hd,i,hi,hc⟩ := hs
  obtain ⟨u,v,w,huv,huw,hvw,he⟩ := card_eq_three.mp hc
  have hu : H.Adj i u := mem_neigh.mp (by simp [he])
  have hv : H.Adj i v := mem_neigh.mp (by simp [he])
  have hw : H.Adj i w := mem_neigh.mp (by simp [he])
  have htwo {x y} (hx : H.Adj i x) (hy : H.Adj i y) (hne : x ≠ y)
      (hsx : x ∈ S) (hsy : y ∈ S) : 3 ≤ S.card := by
    have sub : ({i,x,y} : Finset V) ⊆ S := insert_subset hi (insert_subset hsx (singleton_subset_iff.mpr hsy))
    exact le_trans (card_eq_three.mpr ⟨_,_,_,hx.ne,hy.ne,hne,rfl⟩).symm.le (card_le_card sub)
  rcases Adaptive.retain_one hb hi hd.le hc huv hu hv with hx|hx
  · rcases Adaptive.retain_one hb hi hd.le hc hvw hv hw with hy|hy
    · exact htwo hu hv huv hx hy
    exact htwo hu hw huw hx hy
  rcases Adaptive.retain_one hb hi hd.le hc huw hu hw with hy|hy
  · exact htwo hu hv huv hy hx
  exact htwo hv hw hvw hx hy

theorem TwinBarrier.large (hr : C.RingMember k) (hne : a ≠ b)
    (ht : TwinBarrier (C:=C) k a b) : 8 ≤ (fiber k).card := by
  have hh := ht.2.2.2.2
  unfold NoSplit at hh
  obtain ⟨S,T,hs,ht,hd,has,hat,hbs,hbt⟩ := not_not.mp hh
  have hc := member_twoConnected C.subcubic k
  have hu : 3 ≤ Fintype.card ↥(fiber k) := by
    simpa only [Fintype.card_coe] using three k (nonplain_ring k hr)
  have hb := Source.base (hc.connected hu) (hc.bridgeless hu)
  have hs' := rich_three hb hs
  have ht' := rich_three hb ht
  have he := card_le_univ (insert a (insert b (S ∪ T)))
  rw [card_insert_of_notMem (by simp [hne,has,hat]),
    card_insert_of_notMem (by simp [hbs,hbt]),card_union_of_disjoint hd,
    Fintype.card_coe] at he
  omega

theorem small_root_offer (hm : Normal X r) (ha : Mandate.Remaining X r r)
    (hn : (fiber r).card ≤ 7) (hs : (activeVertices X r).card = 2) :
    RingOffer X r r := by
  obtain ⟨_,h₀,hc,_⟩ := ha.resolve_right (by rintro (h|h) <;> exact h.1 rfl)
  obtain ⟨a,b,hp⟩ := two_active_vertices hs
  have hz := h₀.2.1
  have hx : ¬ C.Exceptional r := fun h => by have := C.exceptional_allowance h; omega
  exact ⟨a,b,hp,ring_run_supply hc.1 hx (hm.2.2.1.closed hz hm.1) hp
    (fun h => by have := h.large hc.1 hp.1; omega),.inl rfl⟩

end Poly.Layout.Physical
