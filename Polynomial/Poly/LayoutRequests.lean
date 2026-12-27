import Poly.LayoutPorts

/-! # Initial two-sided requests at every unreached component

No exponentially large table of requests is formed. The function is
queried only on a supplied shore. Its default split groups boundary labels
by the port at the exterior endpoint.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s : List ℕ} {i j : C.Piece} {u v : Edge C.packing G}

noncomputable def sides (d : Record) (G : SimpleGraph (Fin n)) (C : Cover G) (s : List ℕ)
    (u : Edge C.packing G) := request (graphInput G,d) s (code u)

theorem compatible (h : Recorded d C)
    (ha : Ear.Attached C.exterior j (decode (name d C) s)) :
    Ear.Layer.Respects C.mixed (decode (name d C) s) j (sides d G C s) := by
  intro e he z hz hp
  unfold sides request
  rw [(key_iff h ha he hz).mpr hp]

theorem key_nonconstant (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n))
    (hu : Ear.boundary C.exterior (decode (name d C) s) u) :
    ∃ z, Ear.boundary C.exterior (decode (name d C) s) z ∧ key d s (code z) ≠ key d s (code u) := by
  by_contra! hall
  obtain ⟨a,ha,b,hb,he⟩ := hu
  have ho := out_contact h ha hb he
  have ht : Ear.Attached C.exterior b (decode (name d C) s) := by
    refine ⟨⟨a,ha⟩,hb,?_⟩
    rintro x hx y hy ⟨_,z,hz⟩
    have heq := congrArg Prod.fst (hall z ⟨x,hx,y,hy,hz⟩)
    have ho' := out_contact h hx hy hz
    change outside d s (code z) = outside d s (code u) at heq
    rw [ho'.1,ho.1] at heq
    exact ho'.2.symm.trans ((congrArg C.owner (Fin.ext heq)).trans ho.2)
  obtain ⟨e,z,h1,h2,hne⟩ := (C.mixed_adequate hg hn (ne_of_mem_of_not_mem ha hb).symm).two _ ht
  exact hne ((key_iff h ht h1 h2).mp ((hall e h1).trans (hall z h2).symm))

theorem two_sided (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n))
    (hu : ∃ u, Ear.boundary C.exterior (decode (name d C) s) u) :
    Ear.Request C.exterior (decode (name d C) s) (sides d G C s) := by
  obtain ⟨u,hu⟩ := hu
  have he := head_witness (0,0) ⟨code u,(boundary_mem h s u).mpr hu⟩
  obtain ⟨e,heq⟩ := (in_exterior h).mp (List.mem_filter.mp he).1
  have he' := (boundary_mem h s e).mp (heq.symm ▸ he)
  obtain ⟨z,hz,hne⟩ := key_nonconstant h hg hn he'
  rintro (_|_)
  · exact ⟨z,hz,by rw [sides,request,← heq];simp [hne]⟩
  exact ⟨e,he',by rw [sides,request,← heq];simp⟩

open scoped Classical in
noncomputable def listing (d : Record) (C : Cover G) (S : Finset C.Piece) :=
  (pieces d).filter fun i => decide (∃ k ∈ S, name d C k = i)

noncomputable def initial (d : Record) (C : Cover G) :
    Ear.Requests C.Piece (Edge C.packing G) := fun S => sides d G C (listing d C S)

theorem listing_exact (h : Recorded d C) (S : Finset C.Piece) :
    decode (name d C) (listing d C S) = S := by
  ext v
  simp [listing,name_mem h,(name_inj h).eq_iff]

theorem initial_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) {T : Finset C.Piece} (ht : ∃ y, y ∉ T) :
    Ear.Valid C.exterior T (initial d C) ∧ Ear.Layer.Compatible C.mixed (initial d C) := by
  constructor
  · intro S hs hx
    have hu := Ear.host_access (M:=C.packing) (hg.connected hn) ht S hs hx
    rw [← listing_exact h S] at hu
    have hh := two_sided h hg hn hu
    rw [listing_exact h] at hh
    exact hh
  intro S j ha
  rw [← listing_exact h S] at ha
  have hh := compatible h ha
  rw [listing_exact h] at hh
  exact hh

end Poly.Layout
