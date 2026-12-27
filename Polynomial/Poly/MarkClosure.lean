import Poly.MarkInstall

/-! # One scan suffices for maximality -/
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

theorem scan_spec (h : Recorded d C) (hf : Dispatch.Framed hint d C o j s q.1)
    (he : q.2.1 = name d C r) (hc : Encodes d q Y) (V : Valid Y l)
    {xs : Table} (hx : xs ⊆ stock (graphInput G,d)) :
    let m := xs.foldl (install (data d q G)) l
    Valid Y m ∧ l ⊆ m ∧ ∀ z ∈ xs, ¬eligible d q m z := by
  induction xs generalizing l with
  | nil => exact ⟨V,List.Subset.refl _,by simp⟩
  | cons z xs ih =>
    obtain ⟨e,i,x,hj,rfl⟩ := (stock_mem h).mp (hx List.mem_cons_self)
    obtain ⟨V',hsub,hb⟩ := install_spec h hf he hc V hj
    obtain ⟨V'',hsub',hb'⟩ := ih V' (fun _ hz => hx (List.mem_cons_of_mem _ hz))
    refine ⟨V'',List.Subset.trans hsub hsub',?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact fun hh => hb (eligible_mono hsub' hh)
    exact hb' _ ha

theorem maximal (h : Recorded d C) (hf : Dispatch.Framed hint d C o j s q.1)
    (he : q.2.1 = name d C r) (hc : Encodes d q Y) :
    let l := enlarged (graphInput G,d) q
    ∃ U F g, Grown Y U F g ∧ Represents d C F g l ∧
      Closed Y (numbering d C) (Ear.Wiring.canExtend C) F g := by
  obtain ⟨f,hblock,_⟩ := hf.center
  obtain ⟨⟨U,F,g,M,R⟩,_,hb⟩ := scan_spec h hf he hc (valid_initial h hc hblock.sub)
    (List.Subset.refl _)
  refine ⟨U,F,g,M,R,?_⟩
  intro i hi hs e hn ha x hj hx
  exact hb (record d C e i x) ((stock_mem h).mpr ⟨_,_,_,hj,rfl⟩)
    ((eligible_iff h hc R).mpr ⟨hi,hs,hn,ha,hx⟩)

end
end Poly.Layout.Mark
