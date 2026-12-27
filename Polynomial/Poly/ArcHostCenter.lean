import Poly.ArcHostLift
import Poly.ArcHostAccept

/-! # The earned price of a physical two-exit center -/
namespace Poly.ArcHost
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Poly.Layout.Physical Poly.Unlock.Register
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)} {u : Station}

theorem fresh_rows (p : Layout.Input) (i : ℕ) (u : Station)
    {B : Rows} (hB : B ∈ ArcRun.menu (localPacking p i)) :
    encodeRow (fullRoom p i) (Mandate.solid (localPacking p i)) ∈ tables (augment p i u) ∧
    encodeRow (fullRoom p i) B ∈ tables (augment p i u) := by
  constructor
  · exact in_tables (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)))
  exact in_tables (List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ hB,rfl⟩)))

theorem released_full (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hu : u.2.1 = firstExit (graphInput G,d) w (name d C k)) :
    let U := augment (graphInput G,d) (name d C k) u
    let R := rowAt G d w v l
    (∀ i, Permitted G (fiber k) v X.level (R i) U) ∧
    ∑ i, weight l i * (3 * ((pay (R i) U).length : ℝ)) ≤ toll X P v k := by
  intro U R
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  let V := install (graphInput G,d) w (name d C k) (0,0,0)
  obtain ⟨hv,hf⟩ := released h hw ho he hz (0,0,0)
  have hV : U.1.1.verts = V.1.1.verts := rfl
  have hE : U.2.1 = V.2.1 := hu
  constructor
  · intro i
    exact ⟨fullRoom_inside h k,(hv i).root,(hv i).crossing,(hv i).descends,
      by rw [hE];exact (hv i).reserve⟩
  have hp (i) : pay (R i) U = pay (R i) V := by simp only [pay,hV,hE]
  simp only [hp]
  exact hf

theorem center_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (hp : CenterPair X k a b)
    (hu : u.2.1 = firstExit (graphInput G,d) w (name d C k)) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (augment (graphInput G,d) (name d C k) u) (Wiring.base k) := by
  let p : Layout.Input := (graphInput G,d)
  let i := name d C k
  let z := fullRoom_inside h k
  have hc : Codes (localPacking p i) ((inside k).comap (numbering z)) :=
    (locate_station z).codes
      (show Codes (packing d) (C.packing.comap (Equiv.refl (Fin n))) from packing_codes h)
  obtain ⟨B,hB,hT⟩ := ArcRun.center_table (numbering z) hc hp
  have hs := hp.1.isolated
  obtain ⟨s,hs',hx⟩ := pair_state (v:=v) h hw (down hm.1 hm.2.1) hz hs.1 hs.2.2
    (inside_signal hs.2.1 (hi _ a.property))
  obtain ⟨h₁,h₂⟩ := fresh_rows p i u hB
  obtain ⟨hv,hf⟩ := released_full (v:=v) (u:=u) h hw hm hk hz hu
  obtain ⟨q,hq,he⟩ := pair_earns (u:=augment p i u) (r:=rowAt G d w v l) (weight:=weight l)
    z hv (fullRoom_full h k) hs.1 hT h₁ h₂ hz.accounts.prob s hs' hx hf
  refine ⟨q,hq,he.trans ?_⟩
  unfold Wiring.base toll
  rw [hp.2.1]
  split <;> push_cast <;> linarith

end Poly.ArcHost
