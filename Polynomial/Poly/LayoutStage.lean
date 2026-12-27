import Poly.LayoutAdjacency
import Poly.LayoutFaces

/-! # Local stage of the layout algorithm

Given a set of unreached members and a vertex in it, compute the
component, its central block, the retraction on the component and the
split host with its physical labels, ordinary adjacency and mandatory
vertices. The split is the initial compatible split, before any
overrides coming from previous ears.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev State := Input × ℕ × ℕ × List ℕ
abbrev ES := encPair EI (encPair encUnary (encPair encUnary EL))
abbrev Frame := List ℕ × List ℕ × List Pair × List ℕ × Table × Rows × List ℕ
abbrev EF := encPair EL (encPair EL (encPair EE (encPair EL (encPair ET (encPair ER EL)))))

def parcel (p : State) := component (host p.1) p.2.2.2 p.2.2.1
def center (p : State) := central (host p.1) (pieces p.1.2) (parcel p)
def mapTo (p : State) :=
  (parcel p).map fun i => (i,retract (host p.1) (parcel p) (center p) i)

def stage (p : State) : Frame :=
  let r := network p.1 (parcel p) (center p)
  (parcel p,center p,mapTo p,nodes (center p),r,rows (order p.1.2 + 2) r,needed p.1 p.2.1)

theorem parcel_time : ComputableInPolyTime parcel ES EL :=
  component_time (host_time.comp (fst _ _)) (snd _ _).snd'.snd' (snd _ _).snd'.fst'

theorem center_time : ComputableInPolyTime center ES EL :=
  central_time (host_time.comp (fst _ _)) (pieces_time (fst _ _).snd') parcel_time

theorem mapTo_time : ComputableInPolyTime mapTo ES EE := by
  refine mapWithInput parcel_time ((snd _ _).prod ?_)
  exact retract_time ((host_time.comp (fst EI _)).comp (fst _ _))
    (parcel_time.comp (fst _ _)) (center_time.comp (fst _ _)) (snd _ _)

theorem stage_time : ComputableInPolyTime stage ES EF := by
  have h := network_time (fst EI (encPair encUnary (encPair encUnary EL))) parcel_time center_time
  have hn : ComputableInPolyTime (fun p : State => order p.1.2 + 2) ES encUnary := by
    unfold ES EI Block.Matrix.encInstance
    fun_prop
  have ht : ComputableInPolyTime (fun p : State => needed p.1 p.2.1) ES EL :=
    needed_time.comp (g:=fun p : State => (p.1,p.2.1)) ((fst _ _).prod (snd _ _).fst')
  exact parcel_time.prod (center_time.prod (mapTo_time.prod ((nodes_time center_time).prod
    (h.prod ((rows_time hn h).prod ht)))))

theorem stage_machine : RunsInPolyTime ES EF stage :=
  runsInPolyTime_of_computableInPolyTime stage_time

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece}

theorem root_edge (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hx : name d C x ∈ s) (ho : name d C o ∉ s) :
    ∃ u ∈ partSet d C s, ∃ v ∉ partSet d C s, (Separation.graph C.exterior).Adj u v := by
  have ha : Ear.Access C.exterior (partSet d C s) :=
    Ear.host_access (hg.connected hn) ⟨o,mt in_decode.mp ho⟩
  obtain ⟨z,i,hi,j,hj,he⟩ := ha _ Subset.rfl ⟨x,in_decode.mpr hx⟩
  exact ⟨i,hi,j,hj,ne_of_mem_of_not_mem hi hj,z,he⟩

structure Framed (d : Record) (C : Cover G) (o x : C.Piece) (s : List ℕ)
    (f : Frame) : Prop where
  starts : name d C x ∈ f.1
  privateSet : Ear.Private (Separation.graph C.exterior) (partSet d C s)ᶜ (partSet d C f.1)
  center : ∃ g, Ear.Block C.exterior (partSet d C f.1) (partSet d C f.2.1) g ∧
    ∀ v ∈ partSet d C f.1, (name d C v,name d C (g v)) ∈ f.2.2.1
  proper : Ear.Request C.exterior (partSet d C f.1) (sides d G C f.1)
  respects : ∀ j, Ear.Attached C.exterior j (partSet d C f.1) →
    Ear.Layer.Respects C.mixed (partSet d C f.1) j (sides d G C f.1)
  active : f.2.2.2.2.1 = network (graphInput G,d) f.1 f.2.1
  rows : Read (point d C f.2.1) f.2.2.2.1 f.2.2.2.2.2.1
    (Separation.graph (split d C f.1 f.2.1))
  linked : Separation.Nonseparable (split d C f.1 f.2.1)
  intact : Labelled.noBridge (split d C f.1 f.2.1).a (split d C f.1 f.2.1).b
  marks : ∀ i ∈ partSet d C f.2.1, name d C i ∈ f.2.2.2.2.2.2 ↔ Ear.Wiring.rooted C o i

theorem stage_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hs : s ⊆ pieces d)
    (hx : name d C x ∈ s) (ho : name d C o ∉ s) :
    Framed d C o x s (stage ((graphInput G,d),name d C o,name d C x,s)) := by
  let p : State := ((graphInput G,d),name d C o,name d C x,s)
  have h₁ : parcel p ⊆ s := component_sub
  have h₂ : parcel p ⊆ pieces d := List.Subset.trans h₁ hs
  have h₃ : center p ⊆ parcel p := List.filter_sublist.subset
  have hp : Ear.Private (Separation.graph C.exterior) (partSet d C s)ᶜ (partSet d C (parcel p)) :=
    (host_read h).private_component hs hx
  have hstart : name d C x ∈ parcel p := comp_self hx
  have he := root_edge h hg hn hstart (fun hh => ho (h₁ hh))
  obtain ⟨g,hg',hmap⟩ := (host_read h).central_spec h₂ hp.conn he
  have hr : Ear.Request C.exterior (partSet d C (parcel p)) (sides d G C (parcel p)) := by
    obtain ⟨i,hi,j,hj,_,z,hz⟩ := he
    exact two_sided h hg hn ⟨z,i,hi,j,hj,hz⟩
  have hh := Separation.split_preserves (hg'.nonseparable hp.conn Contraction.loopless hr)
    (hg'.proper hr)
  refine ⟨hstart,hp,⟨g,hg',?_⟩,hr,fun _ ht => compatible h ht,rfl,
    split_read h (List.Subset.trans h₃ h₂) (parcel p),hh.1,hh.2,?_⟩
  · intro v hv
    exact List.mem_map.mpr ⟨_,in_decode.mp hv,Prod.ext rfl (hmap v hv)⟩
  intro v hv
  exact needed_iff h (fun he => ho (he.symm ▸ h₁ (h₃ (in_decode.mp hv))))

end Poly.Layout
