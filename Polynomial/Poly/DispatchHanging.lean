import Poly.DispatchBank

/-! # Locating the exact private component of an off-core contact -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def hangingSet (p : Input) (s t : List ℕ) (z : Pair) :=
  let w := leader p.2 (outside p.2 t z)
  canon p.2 (component (host p) (off s t) w)

@[fun_prop] theorem hangingSet_time {α : Type} {e : α ↪ List Bool}
    {p : α → Input} {s t : α → List ℕ} {z : α → Pair}
    (hp : ComputableInPolyTime p e EI) (hs : ComputableInPolyTime s e EL)
    (ht : ComputableInPolyTime t e EL) (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun i => hangingSet (p i) (s i) (t i) (z i)) e EL :=
  canon_time hp.snd' (component_time (host_time.comp hp) (off_time hs ht)
    (leader_time hp.snd' (outside_time hp.snd' ht hz)))

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {q w : C.Piece} {v : Edge C.packing G}

theorem hanging_spec (h : Recorded d C) (hs : s ⊆ pieces d)
    {g : C.Piece → C.Piece} (hb : Ear.Block C.exterior (partSet d C s) (partSet d C t) g)
    (hq : q ∈ partSet d C t) (hw : w ∈ partSet d C s) (ho : w ∉ partSet d C t)
    (he : C.exterior.joins v q w) :
    ∃ H, Ear.hanging C.exterior (partSet d C s) (partSet d C t) q H ∧
      Ear.boundary C.exterior H v ∧ hangingSet (graphInput G,d) s t (code v) = listing d C H := by
  have ha : (Separation.graph C.exterior).Adj w q := ⟨(ne_of_mem_of_not_mem hq ho).symm,v,he.symm⟩
  have hg : g w = g q := by_contra fun hn => ho (hb.common _ hw _ (hb.sub hq) ha hn)
  rw [hb.fixes q hq] at hg
  obtain ⟨H,hh,hH⟩ := hb.toCollapse.private_fibre hw ho
  rw [hg] at hH
  refine ⟨H,hH,⟨w,hh,q,hH.attached.2.1,he.symm⟩,?_⟩
  have hx : name d C w ∈ off s t :=
    off_mem.mpr ⟨in_decode.mp hw,mt in_decode.mpr ho⟩
  have hp := (host_read h).private_component (s:=off s t) (List.Subset.trans List.filter_sublist.subset hs) hx
  have eq : decode (name d C) (off s t) = partSet d C s \ partSet d C t := by
    ext i; simp only [partSet,in_decode,mem_sdiff,off_mem]
  rw [eq] at hp
  have hu := hp.same (hH.survives (U:=partSet d C t) Subset.rfl hq)
    (in_decode.mpr (comp_self hx)) hh
  obtain ⟨h1,h2⟩ := out_contact h hq ho he
  unfold hangingSet
  dsimp only
  rw [h1,← name_owner h,h2,← canon_eq h,partSet,hu]
end Poly.Layout.Dispatch
