import Poly.MarkClosure
import Poly.MarkLevels

/-! # Polynomial marked-arm extension with the printed order

All outputs are the actual contents of lists computed by polynomial
machines, on the same encoded graph and trunk as the guarded frame.
-/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

variable {W J : Type} [Fintype W] [Fintype J] {P : Dispatch.PlanFor hint d C o r q.1}
  {Y : Ear.Layer.Frame P W J} {e : Edge C.packing G}

open Gap.Ear.Sprout
variable {K D U A : Finset C.Piece} {F B : Finset (Edge C.packing G)}
    {g k : C.Piece → ℕ} {l m : Table} {y : C.Piece}


open GraphicTSP.Input
noncomputable section

theorem level_extra (h : Recorded d C) (R : Represents d C F g l)
    (M : Grown Y U F g)
    (H : Closed Y (numbering d C) (Ear.Wiring.canExtend C) F g) :
    Grown Y U F (earLevel d C l) ∧ Closed Y (numbering d C) (Ear.Wiring.canExtend C) F (earLevel d C l) := by
  have hh (e) (he : e ∈ F) (v) :
      Leads C.exterior (earLevel d C l) e v ↔ Leads C.exterior g e v := by
    obtain ⟨a,_,b,hj,hl⟩ := M.up e he
    have ha : Leads C.exterior g e a := ⟨_,hj,hl⟩
    have hb : Leads C.exterior (earLevel d C l) e a := ⟨_,hj,level_lt h R he hj hl⟩
    exact ⟨fun hv => hb.unique hv ▸ ha,fun hv => ha.unique hv ▸ hb⟩
  refine ⟨⟨M.grows,M.keeps,M.sub,M.within,M.solid,?_,?_,?_,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨v,hv,hv'⟩ := M.up e he
    exact ⟨v,hv,(hh _ he _).mpr hv'⟩
  · exact fun u hu v hv => (hh _ (M.keeps hu) _).mpr (M.unchanged u hu v hv)
  · exact fun v hv u hu hn hh' => M.valid v hv u hu hn ((hh _ hu _).mp hh')
  · exact fun v u hu hn ha e he hm hb =>
      M.unique v u hu hn ((hh _ hu _).mp ha) e he hm ((hh _ he _).mp hb)
  · intro v hv hn
    obtain ⟨e,he,hv'⟩ := M.remote v hv hn
    exact ⟨e,he,(hh _ he _).mpr hv'⟩
  intro i hi hs
  apply H _ hi
  exact ⟨fun u hu v hj hl => hs.1 _ hu _ hj (level_lt h R hu hj hl),
    fun u hu hv => hs.2 _ hu ((hh _ hu _).mpr hv)⟩

theorem extension (h : Recorded d C) (hf : Dispatch.Framed hint d C o j s q.1)
    (he : q.2.1 = name d C r) (hc : Encodes d q Y) :
    let l := enlarged (graphInput G,d) q
    ∃ F, Extra Y (numbering d C) (Ear.Wiring.canExtend C) (partSet d C (starts l)) F
          (fun i => (levels d l).getD (name d C i) 0) ∧
      Closed Y (numbering d C) (Ear.Wiring.canExtend C) F
          (fun i => (levels d l).getD (name d C i) 0) ∧
      ∀ e, e ∈ F ↔ code e ∈ l.map Prod.fst := by
  let l := enlarged (graphInput G,d) q
  obtain ⟨U,F,g,M,R,H⟩ := maximal h hf he hc
  obtain ⟨f,hblock,_⟩ := hf.center
  have hu : partSet d C (starts l) = U := by
    ext i
    rw [partSet,in_decode]
    exact R.starts h M.up (has_exit M hblock.sub)
  obtain ⟨M',H'⟩ := level_extra h R M H
  refine ⟨F,?_,H',?_⟩
  · change Grown Y (partSet d C (starts l)) F (earLevel d C l)
    rw [hu]
    exact M'
  intro e
  constructor
  · intro he
    obtain ⟨i,_,j,hj,hl⟩ := M.up e he
    exact List.mem_map.mpr ⟨_,(R.leads h).mpr ⟨he,hj,hl⟩,rfl⟩
  intro he
  obtain ⟨z,hz,he⟩ := List.mem_map.mp he
  obtain ⟨u,hu,_,_,_,_,rfl⟩ := (R z).mp hz
  exact (code_inj he : u = e) ▸ hu

end
end Poly.Layout.Mark
