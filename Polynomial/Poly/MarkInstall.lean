import Poly.MarkEnlarge
import Poly.MarkEligible
import Poly.MarkTrail
import Poly.MarkMore

/-! # Correctness of one installation -/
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

abbrev Grown (Y : Ear.Layer.Frame P W J) (U : Finset C.Piece) (F : Finset (Edge C.packing G))
    (g : C.Piece → ℕ) :=
  Extra Y (numbering d C) (Ear.Wiring.canExtend C) U F g

def Valid (Y : Ear.Layer.Frame P W J) (l : Table) :=
  ∃ U F g, Grown Y U F g ∧ Represents d C F g l

def data (d : Record) (q : Result) (G : SimpleGraph (Fin n)) : Work :=
  ((d,q),stock (graphInput G,d))

theorem valid_initial (h : Recorded d C) (hc : Encodes d q Y)
    (hD : partSet d C q.1.2.1 ⊆ partSet d C q.1.1) :
    Valid Y (initial (data d q G)) := by
  refine ⟨Y.used,Y.labels,depth Y,?_,(base_repr h hc hD).clipped h⟩
  refine ⟨Subset.rfl,Subset.rfl,Y.used_sub,Y.within,Y.solid hD,?_,fun _ _ _ h => h,
    fun _ _ _ h hn => (hn h).elim,fun _ _ h hn => (hn h).elim,fun _ h hn => (hn h).elim⟩
  intro u hu
  obtain ⟨v,rfl⟩ := Y.has_label hu
  exact ⟨_,Y.start_used v,_,Y.joins_edge v,descends Y hD v⟩

theorem Represents.sub (R : Represents d C F g l) (h : Recorded d C) :
    l ⊆ stock (graphInput G,d) := by
  intro z hz
  obtain ⟨u,_,i,j,hj,_,rfl⟩ := (R z).mp hz
  exact (stock_mem h).mpr ⟨u,i,j,hj,rfl⟩

theorem inserted (T : Trail d C K D U i x A B m)
    (hi : i ∈ U) (hD : U ⊆ K) (hj : C.exterior.joins e i x)
    (ht : Serial C.exterior (insert i A) (insert e B) k)
    (R : Represents d C F g l) (M : ∀ e ∈ F, ∃ v ∈ U, Leads C.exterior g e v)
    (hr : ∀ e ∈ F, ∀ v, Leads C.exterior g e v → Leads C.exterior k e v) :
    Represents d C (F ∪ insert e B) k (l ++ record d C e i x :: m) := by
  apply Represents.add (R.relabel (by
    intro u hu
    obtain ⟨v,_,hv⟩ := M u hu
    exact ⟨_,hv⟩) hr)
  exact T.attach (fun hh => (T.path.part _ hh).2.1 hi) (by simp [End,hD hi]) hj
    (fun _ => List.mem_cons) ht

set_option maxHeartbeats 2000000 in
theorem install_spec (h : Recorded d C) (hf : Dispatch.Framed hint d C o j s q.1)
    (he : q.2.1 = name d C r) (hc : Encodes d q Y) (V : Valid Y l)
    (hj : C.exterior.joins e i x) :
    let z := record d C e i x
    let m := install (data d q G) l z
    Valid Y m ∧ l ⊆ m ∧ ¬eligible d q m z := by
  let z := record d C e i x
  obtain ⟨U,F,g,M,R⟩ := V
  change Valid Y (install (data d q G) l z) ∧ _ ∧ _
  by_cases hb : eligible d q l z
  · obtain ⟨hi,hs,hn,ha,hx⟩ := (eligible_iff h hc R).mp hb
    obtain ⟨f,hblock,_⟩ := hf.center
    have hne : x ≠ i := by
      have hh := Y.loopless e
      unfold Ends.joins at hj
      grind
    have hu (v) := R.starts (i:=v) h M.up (has_exit M hblock.sub)
    obtain ⟨A,B,T⟩ := build_trail h hf he (Y.used_sub hi) hu hx hne
    obtain ⟨k,N,ht,hr,hle⟩ := graftAlong M Y.loopless hblock hi hs ha hj T.path
    have hN : Grown Y (U ∪ A) (F ∪ insert e B) k := by
      convert N using 1
      ext
      simp
    have hT : Serial C.exterior (insert i A) (insert e B) k := by
      convert ht using 1
      ext
      simp
    have hR := (inserted T (M.grows hi) (M.sub.trans hblock.sub) hj hT R M.up hr).clipped h
    have heq : install (data d q G) l z =
        clip (stock (graphInput G,d)) (l ++ z :: trace d q l (name d C i) (name d C x)) :=
      ite_eq_left hb
    change Valid Y (install (data d q G) l z) ∧ l ⊆ install (data d q G) l z ∧
      ¬eligible d q (install (data d q G) l z) z
    rw [heq]
    refine ⟨⟨_,_,_,hN,hR⟩,?_,?_⟩
    · intro a ha'
      exact List.mem_filter.mpr ⟨R.sub h ha',List.contains_iff_mem.mpr (List.mem_append_left _ ha')⟩
    intro hh
    have hs' := ((eligible_iff h hc hR).mp hh).2.1
    exact hn (hs'.2 e (mem_union_right _ (mem_insert_self _ _)) hle)
  have heq : install (data d q G) l z = l := ite_eq_right hb
  change Valid Y (install (data d q G) l z) ∧ l ⊆ install (data d q G) l z ∧
    ¬eligible d q (install (data d q G) l z) z
  rw [heq]
  exact ⟨⟨_,_,_,M,R⟩,List.Subset.refl _,hb⟩

end
end Poly.Layout.Mark
