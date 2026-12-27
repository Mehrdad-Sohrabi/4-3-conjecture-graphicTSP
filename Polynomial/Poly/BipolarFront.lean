import Poly.BipolarChoice
import Poly.LayoutAnchor
namespace Poly.Bipolar
open Poly.Layout Poly.Trim Gap Finset
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {p : Task} {I : V → ℕ} {s t x y z : V} {l : List ℕ}


namespace Fits
variable (f : Fits I H s t p)
include f

theorem candidate (h : Future I p l) (hs : I s ∈ l) (ht : I t ∉ l) (hl : l ⊆ p.2)
    (hu : I x ∉ l) (hx : x ≠ t) : ∃ i, i ∈ options p l := by
  classical
  let F := univ.filter (Border H I l t)
  have hf : F.Nonempty := by
    obtain ⟨u,hi,v,hj,hv,ha⟩ := f.two t (decode I l) (mt in_decode.mp ht)
      ⟨s,in_decode.mpr hs⟩ ⟨x,mt in_decode.mp hu,hx⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,mt in_decode.mpr hj,hv,u,in_decode.mp hi,ha.symm⟩⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image F (fun u => (decode I (side p l (I u))).card) hf
  have hb : Border H I l t u := (mem_filter.mp hu).2
  refine ⟨I u,(f.safe hl).mpr ⟨hb,?_⟩⟩
  intro v hv hvu
  by_contra hn
  let S := univ.filter fun z => I z ∉ l ∧ z ≠ u ∧ I z ∉ side p l (I u)
  have ht' : I t ∈ side p l (I u) := by
    unfold side
    rw [← f.last]
    exact comp_self ((f.nextRest l u t).mpr ⟨ht,hb.2.1.symm⟩)
  obtain ⟨a,ha,b,ho,hb',he⟩ := f.two u S (by simp [S])
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv,hvu,hn⟩⟩
    ⟨s,by simp [S,hs],by rintro rfl;exact hb.1 hs⟩
  obtain ⟨_,ha₁,ha₂,ha₃⟩ := mem_filter.mp ha
  have hbl : I b ∈ l := by
    by_contra h'
    apply ho
    exact mem_filter.mpr ⟨mem_univ _,h',hb',fun hh =>
      ha₃ (f.graph.component_step ((f.nextRest l u a).mpr ⟨ha₁,ha₂⟩) he.symm hh)⟩
  have haf : a ∈ F := mem_filter.mpr ⟨mem_univ _,ha₁,by rintro rfl;contradiction,b,hbl,he⟩
  exact (card_lt_card (f.prefer h ht hb ha₂ ha₃)).not_ge (hm a haf)

theorem base : Future I p (start p) := by
  have h0 (x : V) : I x ∈ start p ↔ x = s := by
    simp [start,← f.first,f.graph.named,f.graph.inj.eq_iff]
  let L := rest p (start p)
  have ht : I t ∈ L := (f.outside _ _).mpr (mt (h0 _).mp f.ne.symm)
  let B := component p.1.1 L p.1.2.2
  have ht' : I t ∈ B := by unfold B; rw [← f.last]; exact comp_self ht
  have hs : s ∉ decode I B := fun hi => (f.outside (start p) s).mp
    (component_sub (in_decode.mp hi)) ((h0 s).mpr rfl)
  intro v hv
  by_contra h
  obtain ⟨u,hu,w,hw,hws,ha⟩ := f.two s (decode I B) hs ⟨t,in_decode.mpr ht'⟩
    ⟨v,mt in_decode.mp h,fun e => hv ((h0 v).mpr e)⟩
  exact hw (in_decode.mpr (f.graph.component_step
    ((f.outside _ w).mpr (mt (h0 w).mp hws)) ha (in_decode.mp hu)))

theorem has_later (h : Future I p l) (hx : I x ∉ l) (hn : x ≠ t) :
    ∃ y, I y ∉ l ∧ H.Adj x y := by
  by_contra! bad
  have hh := h x hx
  rw [← f.last] at hh
  exact f.graph.propagate (rest_sub p l) (fun i => i ≠ x) hn.symm (by
    intro i hi j _ ha _
    rintro rfl
    exact bad i ((f.outside _ _).mp (in_decode.mp hi)) ha.symm) hh rfl

end Fits
end Poly.Bipolar
