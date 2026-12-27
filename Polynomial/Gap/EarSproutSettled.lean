import Gap.EarSproutInherited

/-! # A common pair on an unaugmented member always has an outside connection -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts Sprout
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G}
  {K T U D : Finset C.Piece} {side : Edge C.packing G → Bool} {B J : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}
  {W E : Type} [Fintype W] [Fintype E] {r o k : C.Piece}
  {P : Layer.Plan C.exterior K D side (rooted C o) (prescribed C.packing) r}
  {Y : Layer.Frame P W E}

lemma rail_mark {j : C.Piece} (hp : ¬Contraction.Plain k)
    (hj : (prescribed C.packing).Adj k j) {e} (he : C.rail.label k j = some e) :
    canExtend C k e := by
  have hh := C.marked_edge hj
  change C.pickMark (C.marked k j) = some e at he
  rw [Cover.pickMark,dite_eq_left hh] at he
  obtain rfl := Option.some.inj he
  exact ⟨hp,hh.choose_spec.2⟩

namespace Branching
variable (M : X.Branching Y U B)
include M

lemma paired {f : C.Piece → C.Piece} (h : Block C.exterior K D f)
    (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hprior : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (hR : ∀ x ∈ K, Adequate (C.mixed x))
    (hc : Sprout.Closed Y C.mixed (canExtend C) B X.rank)
    (hd : Layer.Detail C.rail o X.labels X.rank k)
    (hl : ∀ j, (prescribed C.packing).Adj k j → Layer.Recorded C.rail C.mixed X.labels X.rank k j)
    (hm : k ∈ Y.used) (hn : ∀ d ∈ B, Leads C.exterior X.rank d k → d ∈ Y.labels)
    (hp : ¬Contraction.Plain k) (h₂ : (X.outs k).card = 2) : X.Through k ∨ X.Separate k := by
  by_contra! hh
  have hh' := M.inherited hk hprior hy hm hn
  have ha : rooted C o k := by
    by_contra he
    exact hh.2 ((hh'.2.2.2 h₂ (.inl he)).resolve_left hh.1).2.2
  obtain ⟨j,hj,hf⟩ := ha.resolve_left hp
  obtain ⟨hr,_⟩ := hd.resolve_left (fun h => hh.1 (around_useful h)) j hj hf
  obtain ⟨e,he,hz,_⟩ := hl _ hj
  obtain ⟨d,hd,hj'⟩ := C.rail.joins _ _ hj
  obtain rfl := Option.some.inj (hd.symm.trans hz)
  have h₀ : d ∈ B := M.control.2 ⟨d,he⟩ (by rw [(X.external he hj' hr).1];exact M.extra.grows hm)
  have hle : Leads C.exterior X.rank d k := ⟨_,hj',hr⟩
  obtain ⟨u,hu,hu'⟩ := starts M.extra h.sub (hn _ h₀ hle) hle
  have hq : canExtend C k (Y.edge u) := hu.symm ▸ rail_mark hp hj hz
  have hk' := M.out hu'
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((X.outs k).erase (M.wire u)).card by
    rw [card_erase_of_mem hk',h₂];decide)
  obtain ⟨w,rfl,hw',hle'⟩ := M.all_out (M.extra.grows hm) (mem_erase.mp hw).2
  obtain ⟨v,hv,hv'⟩ := M.base_wire (hn _ hw' hle') hle'
  have huv : u ≠ v := fun h => (mem_erase.mp hw).1 ((congrArg M.wire h).trans hv).symm
  have hm' : C.RingMember k := C.mandatory_ring k (.inr ⟨_,hj⟩) hp
  have heq : X.a (M.wire u) = X.a (M.wire v) := by
    rcases X.together_or_separate k h₂.le with hs|⟨t,_,ht⟩
    · exact (hh.2 hs).elim
    exact (ht.2 _ hk').trans (ht.2 _ (M.out hv')).symm
  obtain ⟨x,hx⟩ := hy
  apply hh.1
  apply around_useful
  apply Sprout.forced M.extra h hk hx hc hprior M.control.1 ⟨k,Y.used_sub hm⟩
    (hR k (h.sub (Y.used_sub hm))) u v huv hu' hv' hq _ hn
  exact (mixed_equal hm' hk' (M.out hv')).mpr heq

lemma settled {f : C.Piece → C.Piece} (h : Block C.exterior K D f)
    (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hprior : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (hR : ∀ x ∈ K, Adequate (C.mixed x))
    (hc : Sprout.Closed Y C.mixed (canExtend C) B X.rank)
    (hd : Layer.Detail C.rail o X.labels X.rank k)
    (hl : ∀ j, (prescribed C.packing).Adj k j → Layer.Recorded C.rail C.mixed X.labels X.rank k j)
    (hm : k ∈ U) : X.Settled k := by
  by_cases hv : k ∈ Y.used
  case neg => exact M.remote hm hv
  by_cases hn : ∀ d ∈ B, Leads C.exterior X.rank d k → d ∈ Y.labels
  · exact .inl ⟨(M.inherited hk hprior hy hv hn).good,M.paired h hk hprior hy hR hc hd hl hv hn⟩
  push Not at hn
  obtain ⟨d,hd,hh,hn⟩ := hn
  exact .inr (M.triple hv hd hn hh)

end Branching
end Gap.Ear.Wiring
