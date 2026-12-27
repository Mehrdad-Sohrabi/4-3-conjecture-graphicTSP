import Poly.RedRunSingle

namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {p q t : ↥(fiber k)}
    {n : ℕ} {f : Fin n ≃ ↥(fiber k)} {A : Trim.Rows}

include X in
theorem red_one_shore (hA : Trim.Codes A ((Contraction.inside k).comap f))
    (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ht : ∀ i ∈ corners C k, i ≠ t → (neigh (Contraction.inside k) i).card = 3)
    (hh : LockedSites (Contraction.inside k) p q) :
    ∃ S, p ∉ S ∧ q ∉ S ∧ Shore.d (Contraction.inside k) S = 2 ∧
      Detached.Realized f (Contraction.inside k) S (Detached.list A) := by
  have hn := nonplain_ring k hr
  have hb := X.internal_connected k hn
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hf : PairNeighbors (Contraction.inside k) (corners C k) := ring_pair hn
  obtain ⟨S,hs,h₀⟩ := red_rich_away hb hf ht hh.1 hh.2.2.1
  obtain ⟨Z,hZ,hm⟩ := X.shrink_rich hn hs h₀
  have h₁ : t.val ∉ Z := fun h => h₀ (by simpa using hZ h)
  have h₂ (v : V) (hv : v ∈ Z) (hc : C.Corner v) : (X.insideAt k v).card ≠ 2 := by
    let i : ↥(fiber k) := ⟨v,hm.sub.1 hv⟩
    have h₃ := ht i (mem_filter.mpr ⟨mem_univ _,hc⟩) (fun h => h₁ (congrArg Subtype.val h ▸ hv))
    rw [X.vertex_measure k Subset.rfl] at h₃
    exact ne_of_eq_of_ne h₃ (by decide)
  obtain ⟨x,y,a,b,hxy,ha,hb',hx,hy,hprep⟩ := X.red_prepare hr hex hm h₂
  have hz := X.minimal_shore hm
  have ht' : t ∉ Blocks.shore (fiber k) Z := mt Blocks.mem_shore.mp h₁
  exact ⟨_,red_minimal_away hz hd hf ht hh.1 hh.2.2.1 ht',
    red_minimal_away hz hd hf ht hh.2.1 hh.2.2.2 ht',hz.size,
    Detached.realize hA hz.base hz.size hxy ha hb' hx hy hprep⟩

end Poly.Layout.Physical
