import Gap.AdaptiveShell

/-! # Inserting the adaptive family from the minimal shore -/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {z c k i : ℕ} {b : J.Edge} {X Y : Type}

namespace Shell
variable (L : Shell J U z c k b) (R : Placement (graph J U z) z k)

def fixed (f : J.Edge) : ℝ :=
  if f ∈ internalLabels J U then 0 else if rear L.outer f ∈ U then 1 else reserved L.outer f

lemma cost_inside {f} (hf : f ∈ internalLabels J U) (e : (graph J U z).Edge) (he : old e = f) :
    reserved (L.rank R) f = reserved R.rank e := by
  subst f
  have hm := ((inside_ends U (L.rank R) _).mp hf).1
  rw [L.inner_rear R e hf] at hm
  unfold reserved
  rw [L.inner_rear R e hf,L.inner_out R hm (R.low _)]

lemma cost_outside {f} (hf : f ∉ internalLabels J U) :
    reserved (L.rank R) f = L.fixed f := by
  rw [fixed,ite_eq_right hf,reserved,L.same_rear R hf]
  by_cases hh : rear L.outer f ∈ U
  · rw [ite_eq_left hh]
    have he : rear L.outer f = k := by
      by_contra hn
      exact hf (L.internal_of R hh hn (L.same_rear R hf))
    have hit := (L.pin_out R f).mp ((L.same_rear R hf).trans he)
    have eq : outgoing J (L.rank R) k = {b} := by
      ext e; rw [mem_out,L.pin_out,mem_singleton]
      exact and_iff_left hit.2
    rw [he,eq,card_singleton,ite_eq_left rfl]
  · have hn := hh
    rw [ite_eq_right hh,L.outside R hn]
    rfl

lemma cost_lift (H : Cubic3 (graph J U z)) (e : (graph J U z).Edge) :
    reserved (L.rank R) (old e) = L.fixed (old e) + reserved R.rank e := by
  by_cases hf : old e ∈ internalLabels J U
  · rw [L.cost_inside R hf e rfl,fixed,ite_eq_left hf,zero_add]
  have ht := mem_touch.mp (old_mem e)
  have hc : old e ∈ boundary J U := by
    rw [Cubic3.cross_mem]
    simp only [internalLabels,mem_filter,mem_univ,true_and] at hf
    tauto
  have hr := (R.high e).mpr ((hub_incident L.source e).mpr hc)
  rw [L.cost_outside R hf,reserved,hr,R.start_card (Regular.of3 H) ((mem_graph _).mpr (.inl rfl))]
  norm_num

def liftBase (D : (graph J U z).Edge → ℝ) (f : J.Edge) :=
  L.fixed f + if h : f ∈ touched J U then D (number J U z ⟨f,h⟩) else 0

lemma mark_old (d e : (graph J U z).Edge) : mark (old d) (old e) = mark d e := by
  simp [mark,old_inj.eq_iff]

def insert (h : Cubic3 J) (hu : ThreeShore J U) (F : Family (graph J U z) z k X Y)
    (hc : ∀ x, (F.C x).v ∈ U) (hd : ∀ y, (F.D y).v ∈ U) :
    Family J z c X Y where
  C x := transport hu L.source (F.C x) (hc x)
  D y := transport hu L.source (F.D y) (hd y)
  place x y := L.combine (F.place x y)
  baseline := L.liftBase F.baseline
  rule x y f := by
    dsimp only [combine,transport,liftBase]
    by_cases hf : f ∈ touched J U
    · obtain ⟨e,rfl⟩ := exists_old z hf
      have eq : number J U z ⟨old e,hf⟩ = e :=
        (number J U z).apply_symm_apply e
      rw [dite_eq_left hf,eq,L.cost_lift _ (contract h hu L.source),mark_old,mark_old,mark_old]
      linarith [F.rule x y e]
    · have hm (e : (graph J U z).Edge) : mark (old e) f = 0 :=
        ite_eq_right (fun (he : f = old e) => hf (he.symm ▸ old_mem e))
      have hn : f ∉ internalLabels J U := fun h' => hf (mem_touch.mpr (.inl (mem_filter.mp h').2.1))
      rw [dite_eq_right hf,hm,hm,hm,L.cost_outside _ hn]

theorem family (h : Cubic3 J) (m : Minimal J U) (L : Shell J U z c k b) :
    ∃ (X Y : Type) (F : Family J z c X Y), Favourable F.C F.D := by
  have hu := m.shore
  have K := contract h hu L.source
  obtain ⟨d,hd⟩ := exists_old z (local_touch L.place L.near)
  have hz := (hub_incident L.source d).mpr (show old d ∈ boundary J U from hd.symm ▸ L.pin)
  have hk := (local_incident L.source L.place d).mpr (show J.Incident (old d) k from hd.symm ▸ L.near)
  have hne : k ≠ z := ne_of_mem_of_not_mem L.place L.source
  have hj : Joins d z k := by
    unfold MGraph.Incident at hz hk
    unfold Joins
    exact by rcases hz with hz|hz <;> rcases hk with hk|hk <;> grind [Prod.ext_iff]
  obtain ⟨S,T,A,P,C,hgood⟩ := Flexible.adaptive (primitive h m L.source)
    (K.simple (size hu L.source)) K.three hj
  let F : Family (graph J U z) z k (Meet S z) (Fork T k) := {
    C := fun x => (C.C x).toTurn
    D := fun y => (C.D y).toTurn
    place := fun x y => ⟨P.rank x y,P.down x y A,P.first_iff x y A,P.not_last x y A,
      fun _ hi => P.sizes x y A hi⟩
    baseline := fun f => coefficient P f + bonus C f
    rule := fun x y => P.balance C x y A }
  have hc (x) : (F.C x).v ∈ U := by
    change (C.C x).v ∈ U
    rw [(C.C x).at_vertex]
    exact ((mem_graph _).mp (A.src_vert (mem_erase.mp x.property).2)).resolve_left
      (mem_erase.mp x.property).1
  have hd (y) : (F.D y).v ∈ U := by
    change (C.D y).v ∈ U
    rw [(C.D y).at_vertex]
    exact ((mem_graph _).mp (A.dst_vert y.property.1)).resolve_left
      (ne_of_mem_of_not_mem y.property.1 A.s_out)
  exact ⟨_,_,L.insert h hu F hc hd,lift_fees h hu L.source hc hd hgood⟩

end Shell
end Gap.Adaptive.Cut
